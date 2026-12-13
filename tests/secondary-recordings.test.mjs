import test from 'node:test';
import assert from 'node:assert/strict';
import { wavBlob } from '../js/audio.mjs';
import { mergeSecondaryRecordings } from '../js/secondary-recordings.mjs';
import { secondarySource, sortSecondaryFiles, secondaryNames, readSecondary, retainedSecondary, renderSecondary, secondaryClips, attachSecondary, validateSecondary } from '../js/secondary-sections.mjs';
import { prepareAudio } from '../js/audio-import.mjs';
import { keepDecodedAudio } from '../js/file-vad.mjs';
import { renderTranscript, transcribeFile } from '../js/soniox.mjs';
import { createManualVADSession, cancelManualVAD } from '../js/manual-vad.mjs';
import { vadDownloadFile } from '../js/vad-download.mjs';

const names = ['R-00040_2610251509_SVOS.WAV','R-00041_2610251511_SVOS.WAV','R-00058_2610251719_SVOS.WAV'];
const source = (name, value = 1000) => new File([wavBlob([new Int16Array(16000).fill(value)])],name,{type:'audio/wav'});
function session({silent = [], fail = null} = {}) {
  const calls = []; let closes = 0;
  return {calls,get closes(){return closes;},create:() => ({prepare:async file => {
    calls.push(file.name);
    if (file.name === fail) throw new Error('Input decode failed');
    return silent.includes(file.name) ? {empty:true} : {file, timing:null};
  },close(){closes++;}})};
}

test('filename dates are parsed strictly and selection order is chronological, including tied minutes and midnight', () => {
  assert.deepEqual(secondarySource(names[2]),{name:names[2],date:'2026-10-25',time:'17:19',sequence:58});
  const sorted = sortSecondaryFiles([source('R-00059_2610260001_SVOS.WAV'),source(names[2]),source(names[0]),source('R-00039_2610251509_SVOS.WAV')]);
  assert.deepEqual(sorted.map(item=>item.source.time),['15:09','15:09','17:19','00:01']);
  assert.equal(sorted[0].source.sequence,39);
  for (const name of ['test.wav','R-1_2610321509_SVOS.WAV','R-1_2602291509_SVOS.WAV','R-1_2610252400_SVOS.WAV','R-1_2610251560_SVOS.WAV']) assert.throws(()=>secondarySource(name));
  assert.throws(()=>sortSecondaryFiles([source(names[0]),source(names[0])]),/Duplicate/);
  assert.throws(()=>sortSecondaryFiles([]),/Choose between/);
});

test('merge uses one session, skips silent audio, preserves PCM and keeps all dated source headings',async()=>{
  const runner=session({silent:[names[1]]});
  const result=await mergeSecondaryRecordings([source(names[2],3000),source(names[1]),source(names[0],1000)],()=>{},runner.create);
  assert.deepEqual(runner.calls,names);assert.equal(runner.closes,1);
  assert.equal(result.file.name,'secondary rec - 2026-10-25_15-09-00_to_17-19-00_(0m2s).wav');
  const parsed=await readSecondary(result.file),view=new DataView(await parsed.file.arrayBuffer());
  assert.equal(parsed.file.size,64044);assert.equal(view.getInt16(44,true),1000);assert.equal(view.getInt16(32044,true),3000);
  assert.deepEqual(parsed.secondary.ranges,[[0,16000,0],[16000,16000,2]]);
  const text=renderSecondary(parsed.secondary,['Speaker 1: First',undefined,'Speaker 1: Last']);
  assert.match(text,/^secondary rec - .*_VAD-0m2s\.txt/);
  assert.ok(text.indexOf('15:09 —')<text.indexOf('15:11 —'));assert.ok(text.indexOf('15:11 —')<text.indexOf('17:19 —'));
  assert.match(text,/15:11[^]*\[No speech detected\.\]/);assert.equal(text.match(/Speaker 1:/g).length,2);
  assert.doesNotMatch(text,/\(15:/,'filename times must not become invented clock timestamps inside clips');
});

test('all silence and any failed source produce no partial merged output and always close the session',async()=>{
  const empty=session({silent:names});assert.deepEqual(await mergeSecondaryRecordings(names.map(name=>source(name)),()=>{},empty.create),{empty:true});assert.equal(empty.closes,1);
  const bad=session({fail:names[1]});await assert.rejects(mergeSecondaryRecordings(names.map(name=>source(name)),()=>{},bad.create),/decode failed/);assert.equal(bad.closes,1);
});

test('titles use full dates across midnight and the last filename time rather than guessed voice-activation duration',async()=>{
  const runner=session();
  const result=await mergeSecondaryRecordings([source('R-00059_2610260001_SVOS.WAV'),source('R-00058_2610252359_SVOS.WAV')],()=>{},runner.create);
  assert.equal(result.file.name,'secondary rec - 2026-10-25_23-59-00_to_2026-10-26_00-01-00_(0m2s).wav');
  assert.equal(secondaryNames(result.secondary).transcript,'secondary rec - 2026-10-25_23-59-00-000_to_2026-10-26_00-01-00-000_VAD-0m2s.txt');
});

test('new VAD cuts preserve file sections across removed audio and a downloaded VAD-only reimport',async()=>{
  const runner=session(),merged=await mergeSecondaryRecordings(names.map(name=>source(name)),()=>{},runner.create);
  const secondary=retainedSecondary(merged.secondary,[[8000,16000],[40000,8000]],24000);
  assert.deepEqual(secondary.ranges,[[0,8000,0],[8000,8000,1],[16000,8000,2]]);
  const output=await vadDownloadFile({file:new File([wavBlob([new Int16Array(24000)])],'merged.wav'),timing:null,secondary});
  const parsed=await prepareAudio(output);assert.deepEqual(parsed.secondary,secondary);assert.equal(parsed.file.size,48044);
  const decoded=new TextDecoder().decode(await parsed.file.arrayBuffer());assert.ok(!decoded.includes('R-00040'));
});

test('metadata validation rejects malformed ranges and changed filename dates',async()=>{
  const map={version:3,sampleRate:16000,sources:[secondarySource(names[0])],ranges:[[0,16000,0]]};
  assert.throws(()=>validateSecondary({...map,ranges:[[1,16000,0]]},16000));
  assert.throws(()=>validateSecondary({...map,sources:[{...map.sources[0],time:'12:00'}]},16000));
  const file=await attachSecondary(source(names[0]),map);
  const buffer=new Uint8Array(await file.arrayBuffer());
  const at=Buffer.from(buffer).indexOf('"version":3');buffer[at+10]='9'.charCodeAt(0);
  await assert.rejects(readSecondary(new File([buffer],'broken.wav')),/Invalid secondary/);
});

test('Soniox uploads each non-silent source separately, then returns one ordered transcript',async()=>{
  const runner=session({silent:[names[1]]});
  const merged=await mergeSecondaryRecordings([source(names[2],3000),source(names[1]),source(names[0],1000)],()=>{},runner.create);
  const original=globalThis.fetch,uploads=[],jobs=[],deletes=[],outputs=[];
  globalThis.fetch=async(url,options={})=>{
    let result={};
    if (url.endsWith('/files')&&options.method==='POST'){
      assert.equal(deletes.length,uploads.length*2,'previous job is cleaned up before the next upload');
      uploads.push(options.body.get('file'));result={id:`file-${uploads.length}`};
    }
    else if (url.endsWith('/transcriptions')&&options.method==='POST'){jobs.push(JSON.parse(options.body));result={id:`job-${jobs.length}`};}
    else if (url.endsWith('/transcript'))result=jobs.length===1
      ? {tokens:[{text:'Hello',speaker:1,start_ms:0}]} : {text:'There, with no token timestamps'};
    else if (options.method==='DELETE')deletes.push(url);
    else result={status:'completed'};
    return new Response(JSON.stringify(result));
  };
  try {
    const text=await transcribeFile(merged.file,'test',false,(status,transcript,error,context)=>{
      if(transcript !== undefined) outputs.push({transcript,context});
    });
    assert.deepEqual(uploads.map(file=>file.name),[names[0],names[2]].map(name=>name.replace('.WAV','.wav')));
    assert.equal(jobs.length,2);assert.ok(jobs.every(job=>job.enable_speaker_diarization));
    for (const [index,file] of uploads.entries()) {
      assert.equal(file.size,32044);assert.equal(await readSecondary(file),null);
      assert.equal(new DataView(await file.arrayBuffer()).getInt16(44,true),index===0 ? 1000 : 3000);
    }
    assert.equal(deletes.length,4);
    assert.match(text,/15:09[^]*Speaker 1: Hello[^]*15:11[^]*\[No speech detected\.\][^]*17:19[^]*There, with no token timestamps/);
    assert.deepEqual(outputs,[{transcript:text,context:{filename:secondaryNames(merged.secondary).transcript}}]);
  } finally {globalThis.fetch=original;}
});

test('a failed source prevents publishing a partial transcript and names the failed source', async()=>{
  const merged=await mergeSecondaryRecordings(names.map(name=>source(name)),()=>{},session().create);
  const original=globalThis.fetch, uploads=[], deletes=[];
  globalThis.fetch=async(url,options={})=>{
    if (url.endsWith('/files') && options.method==='POST') {
      uploads.push(options.body.get('file').name);
      return uploads.length===2 ? new Response(null,{status:500}) : Response.json({id:'file'});
    }
    if (url.endsWith('/transcriptions') && options.method==='POST') return Response.json({id:'job'});
    if (url.endsWith('/transcript')) return Response.json({text:'First result'});
    if (options.method==='DELETE') deletes.push(url);
    return Response.json({status:'completed'});
  };
  try {
    await assert.rejects(transcribeFile(merged.file,'test',true,(_status,text)=>assert.equal(text,undefined)), /2\/3.*R-00041.*500/);
    assert.equal(uploads.length,2);
    assert.equal(deletes.length,2);
  } finally {globalThis.fetch=original;}
});

test('a shared manual VAD session reuses one worker and page close cancels its current job',async()=>{
  const original=globalThis.Worker;let starts=0,terminations=0,resolveStarted;
  const started=new Promise(resolve=>resolveStarted=resolve);
  globalThis.Worker=class {
    constructor(){starts++;}terminate(){terminations++;}
    postMessage({prepared}){if(prepared.file.name===names[2]){resolveStarted();return;}queueMicrotask(()=>this.onmessage({data:{result:{file:prepared.file,timing:null}}}));}
  };
  let runner;
  try {
    runner=createManualVADSession();await runner.prepare(source(names[0]));await runner.prepare(source(names[1]));
    const pending=runner.prepare(source(names[2]));await started;cancelManualVAD();await assert.rejects(pending,/cancelled/);
    runner.close();assert.equal(starts,1);assert.equal(terminations,1);
  } finally {runner?.close();globalThis.Worker=original;}
});

test('REC and SVOS files merge together in filename order with unadjusted titles and source headings',async()=>{
  const rec='R-00059_2610252019_REC.WAV',runner=session();
  assert.deepEqual(secondarySource(rec),{name:rec,date:'2026-10-25',time:'20:19',sequence:59});
  assert.equal(secondarySource('R-00059_2610252019_rec.wav').time,'20:19');
  const merged=await mergeSecondaryRecordings([source(rec,3000),source(names[2],2000),source(names[0],1000)],()=>{},runner.create);
  assert.deepEqual(runner.calls,[names[0],names[2],rec]);
  assert.equal(merged.file.name,'secondary rec - 2026-10-25_15-09-00_to_20-19-00_(0m3s).wav');
  const prepared=await readSecondary(merged.file);assert.equal(prepared.secondary.version,3);
  const text=renderSecondary(prepared.secondary,['Speaker 1: First','Speaker 2: Middle','Speaker 1: REC clip']);
  assert.match(text,/15:09[^]*Speaker 1: First[^]*17:19[^]*Speaker 2: Middle[^]*20:19 — R-00059_2610252019_REC.WAV[^]*Speaker 1: REC clip/);
  assert.match(secondaryNames(prepared.secondary).transcript,/_20-19-00-000_VAD-0m3s\.txt$/);
});

test('date-and-time filenames support recorder separators and validate seconds',()=>{
  for (const name of ['2026-12-02 23/09/48.mp3','2026-12-02 23:09:48.MP3',
    '2026-12-02_23-09-48.wav','2026-12-02T23.09.48.m4a']) {
    assert.equal(secondarySource(name).date,'2026-12-02');
    assert.equal(secondarySource(name).time,'23:09:48');
  }
  for (const name of ['2026-12-02 23-09-60.mp3','2026-02-29 23-09-48.wav','2026-12-02 23-09-48.exe'])
    assert.throws(()=>secondarySource(name));
  const compact = '2026-12-08 002200.mp3';
  assert.deepEqual(secondarySource(compact),{name:compact,date:'2026-12-08',time:'00:22:00',sequence:0});
  assert.throws(()=>secondarySource('2026-12-08 246000.mp3'),/Invalid date or time/);
});

test('recording WAV names sort by the first timestamp, including a stop date after midnight',()=>{
  const morning='2026-12-10_07-37-56_to_09-48-19_(54m19s).wav';
  const later='2026-12-10_09-48-20_to_14-09-12_(24m42s).wav';
  const overnight='2026-12-10_23-10-55_to_2026-12-11_03-19-40_(1h12m7s).WAV';
  const sorted=sortSecondaryFiles([source(overnight),source(later),source(morning)]);
  assert.deepEqual(sorted.map(({source})=>source.time),['07:37:56','09:48:20','23:10:55']);
  assert.ok(sorted.every(({source})=>source.date==='2026-12-10'));
  assert.throws(()=>secondarySource('2026-02-30_09-48-20_to_14-09-12_(24m42s).wav'),/Invalid date or time/);
  assert.throws(()=>secondarySource(later.replace('.wav','.exe')),/Unsupported secondary filename/);
});

test('Secondary rec exports can be reselected and retain original sections and offsets in a mixed batch',async()=>{
  const name='secondary rec - 2026-12-13_12-15-01_to_16-11-08_(2h38m46s).wav';
  assert.equal(secondarySource(name).time,'12:15:01');
  const first='2026-12-13_12-15-01.wav', middle='2026-12-13_15-00-00.wav', last='2026-12-13_16-11-08.wav';
  const file=new File([wavBlob([new Int16Array(48000).fill(1000),new Int16Array(48000).fill(3000)],null,{sampleRate:48000})],name);
  const exported=await attachSecondary(file,{version:4,sampleRate:48000,sources:[first,last].map(secondarySource),
    ranges:[[0,48000,0,288000],[48000,48000,1,2160000]]});
  const merged=await mergeSecondaryRecordings([source(middle,2000),exported],()=>{},()=>({
    async prepare(file,_status,includeSourceOffsets){
      const prepared=await prepareAudio(file);
      return keepDecodedAudio({...prepared,includeSourceOffsets});
    },close(){},
  }),undefined,{detector:'none'});
  const prepared=await prepareAudio(merged.file);
  assert.deepEqual(prepared.secondary.sources.map(source=>source.name),[first,middle,last]);
  assert.deepEqual(prepared.secondary.ranges,[[0,16000,0,96000],[16000,16000,1,0],[32000,16000,2,720000]]);
  const samples=new DataView(await prepared.file.arrayBuffer());
  assert.deepEqual([44,32044,64044].map(byte=>samples.getInt16(byte,true)),[1000,2000,3000]);
});

test('mixed recordings keep original speaker clocks through WAV download and a second VAD pass',async()=>{
  const legacy='R-00001_2612022309_REC.WAV', mp3='2026-12-02 23-09-48.mp3';
  const calls=[];
  const merged=await mergeSecondaryRecordings([new File(['mp3 fixture'],mp3,{type:'audio/mpeg'}),source(legacy)],()=>{},()=>({
    async prepare(file, _status, includeSourceOffsets) {
      calls.push([file.name,includeSourceOffsets]);
      return file.name===mp3 ? {
        file:new File([wavBlob([new Int16Array(32000)])], 'processed.wav', {type:'audio/wav'}),
        sourceOffsets:[[32000,16000],[192000,16000]],
      } : {file};
    },
    close(){},
  }));
  assert.deepEqual(calls,[[legacy,false],[mp3,true]]);
  assert.equal(merged.file.name,'secondary rec - 2026-12-02_23-09-00_to_23-09-48_(0m3s).wav');
  const {file,secondary}=await readSecondary(merged.file);
  assert.equal(secondary.version,4);
  assert.deepEqual(secondary.ranges,[[0,16000,0],[16000,16000,1,32000],[32000,16000,1,192000]]);
  const clips = await secondaryClips(file,secondary);
  const text = renderSecondary(secondary,[
    renderTranscript({tokens:[{start_ms:0,speaker:1,text:'Legacy'}]},true,clips[0].timing),
    renderTranscript({tokens:[{start_ms:0,speaker:1,text:'First'},{start_ms:1000,speaker:2,text:'Second'}]},true,clips[1].timing),
  ]);
  assert.match(text,/23:09 — R-[^]*\n\nSpeaker 1: Legacy/);
  assert.match(text,/23:09:48 — 2026-12-02 23-09-48.mp3[^]*\(23:09:50\) Speaker 1: First[^]*\(23:10:00\) Speaker 2: Second/);
  const trimmed=retainedSecondary(secondary,[[24000,20000]],20000);
  assert.deepEqual(trimmed.ranges,[[0,8000,1,40000],[8000,12000,1,192000]]);
  assert.throws(()=>validateSecondary({...secondary,ranges:[[0,16000,0],[16000,32000,1]]},48000),/timestamps/);
});

test('Unix WAV names use Norway time and can be selected with existing filename formats', () => {
  assert.deepEqual(secondarySource('1796280496.WAV'),
    {name:'1796280496.WAV',date:'2026-12-03',time:'07:48:16',sequence:0});
  const summer = Date.parse('2026-07-10T22:15:00Z') / 1000 + '.wav';
  assert.equal(secondarySource(summer).date,'2026-07-11');
  assert.equal(secondarySource(summer).time,'00:15:00');
  const mixed = ['1796284038.WAV','2026-12-03 08-05-00.wav','1796280496.WAV'];
  assert.deepEqual(sortSecondaryFiles(mixed.map(name => source(name))).map(item => item.source.name),
    [mixed[2],mixed[1],mixed[0]]);
  for (const name of ['17962804960.WAV','1796280496.mp3','1796280496-extra.WAV'])
    assert.throws(() => secondarySource(name), /Unsupported secondary filename/);
});

test('Unix WAV crop offsets and VAD gaps survive download and reimport, including the daylight-saving change', async () => {
  const name = Date.parse('2026-10-25T00:59:50Z') / 1000 + '.WAV';
  const later = Date.parse('2026-10-25T01:00:10Z') / 1000 + '.WAV';
  assert.deepEqual(sortSecondaryFiles([source(later),source(name)]).map(item => item.source.name),[name,later]);

  const crop = {startFrame:16000 * 5,endFrame:16000 * 20,sampleRate:16000};
  const merged = await mergeSecondaryRecordings([source(name)], () => {}, () => ({
    async prepare(file, _status, includeSourceOffsets, wavCrop) {
      assert.equal(file.name,name);
      assert.equal(includeSourceOffsets,true);
      assert.deepEqual(wavCrop,crop);
      return {
        file:new File([wavBlob([new Int16Array(32000)])], 'processed.wav',{type:'audio/wav'}),
        sourceOffsets:[[16000 * 6,16000],[16000 * 15,16000]],
      };
    },
    close(){},
  }), crop);
  const clean = await readSecondary(merged.file);
  const {file,secondary} = await prepareAudio(await vadDownloadFile(clean));
  assert.equal(secondary.version,4);
  assert.deepEqual(secondary.ranges,[[0,16000,0,96000],[16000,16000,0,240000]]);
  const [clip] = await secondaryClips(file,secondary);
  const section = renderTranscript({tokens:[
    {start_ms:0,speaker:1,text:'Before'},
    {start_ms:1000,speaker:2,text:'After'},
  ]},true,clip.timing);
  const text = renderSecondary(secondary,[section]);
  assert.match(text,/02:59:50 — [0-9]+\.WAV\n\n\(02:59:56\) Speaker 1: Before\n\n\(02:00:05\) Speaker 2: After/);
});
