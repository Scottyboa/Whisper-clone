import test from 'node:test';
import assert from 'node:assert/strict';
import { createServer } from 'node:http';
import { spawn, spawnSync } from 'node:child_process';
import { readFile, mkdir, mkdtemp, readdir, rm } from 'node:fs/promises';
import { fileURLToPath } from 'node:url';
import { resolve, join } from 'node:path';
import { tmpdir } from 'node:os';
import { protocol } from './helpers/browser.mjs';

const executable=process.env.WHISPER_TEST_CHROME;
const fireRedFixtures=process.env.WHISPER_TEST_FIRERED_ASSETS;
const canSpeak=spawnSync('ffmpeg',['-hide_banner','-filters'],{encoding:'utf8'}).stdout?.includes('flite');
const root=fileURLToPath(new URL('../',import.meta.url));
const delay=ms=>new Promise(resolve=>setTimeout(resolve,ms));

test('Chrome Secondary rec supports batch outputs, hum capture, cropping, real Silero and FireRed, and No VAD',
  {skip:!executable||!canSpeak,timeout:60000},async()=>{
  const directory=await mkdtemp(join(tmpdir(),'whisper-secondary-')),downloads=join(directory,'downloads');await mkdir(downloads);
  const make=args=>{const result=spawnSync('ffmpeg',['-v','error','-y',...args]);assert.equal(result.status,0,result.stderr.toString());};
  make(['-f','lavfi','-i','flite=text=This is the first recording. It contains a clear spoken sentence for the speech detector.:voice=slt','-af','adelay=2000,apad=pad_dur=2','-ar','16000','-ac','1',join(directory,'first.wav')]);
  make(['-f','lavfi','-i','flite=text=This is another recording. We are keeping this speech in the second part of the merged audio.:voice=slt','-af','adelay=2000,apad=pad_dur=2','-ar','48000','-ac','2','-c:a','libmp3lame',join(directory,'last.mp3')]);
  make(['-f','lavfi','-i','anullsrc=r=16000:cl=mono','-t','2',join(directory,'silent.wav')]);
  make(['-f','lavfi','-i','aevalsrc=0.12*sin(2*PI*50*t)|-0.12*sin(2*PI*50*t):s=48000','-t','7',
    '-c:a','pcm_s16le',join(directory,'hum.wav')]);
  let modelLoads=0;
  let fireRedLoads=0;
  const fixtures={
    '/js/graph.mjs':`export class MailControl{constructor(options){Object.assign(this,options);window.testCommand=options.onCommand;this.active=false}async client(){return {}}unlink(){}}`,
    '/js/device-control.mjs':`export const RECENT_MS=30000,PRESENCE_TTL=120000;export class DeviceControl{constructor(options){Object.assign(this,options);this.active=false;this.rows=[];this.pending=new Map()}async connect(){}disconnect(){}}`,
    '/js/transcript-drive.mjs':`export class TranscriptDrive{async token(options){window.testDriveAuth.push(options);this.account={homeAccountId:'fixture-account'};return 'token'}async upload(text,options){window.testDriveUploads.push({text,options});return options.name}}`,
  };
  const server=createServer(async(request,response)=>{
    try{
      const path=new URL(request.url,'http://localhost').pathname;
      if(path.endsWith('/silero_vad_legacy.onnx'))modelLoads++;
      if(path.endsWith('/fireredvad_stream_vad_with_cache.onnx'))fireRedLoads++;
      let body;
      if(fixtures[path])body=fixtures[path];
      else if(fireRedFixtures && path==='/js/firered-vad.mjs')body=(await readFile(join(root,'js/firered-vad.mjs'),'utf8'))
        .replace(/'(?:https:\/\/raw\.githubusercontent\.com|https:\/\/cdn\.jsdelivr\.net)[^']+\/';/g,"new URL('/test-fire-red/', import.meta.url).href;");
      else if(fireRedFixtures && /^\/test-fire-red\/[\w.-]+$/.test(path))body=await readFile(join(fireRedFixtures,path.split('/').at(-1)));
      else if(/^\/(?:(first|silent|hum)\.wav|last\.mp3)$/.test(path))body=await readFile(join(directory,path.slice(1)));
      else if(path==='/'){
        const setup=`<script>
          sessionStorage.setItem('whisper-clone.soniox-key','fixture-only');
          window.testPayloads=[];window.testJobs=[];window.testDownloads=[];window.testDriveUploads=[];window.testDriveAuth=[];window.testDeletes=[];
          const objectURLs=new Map(),nativeURL=URL.createObjectURL.bind(URL),nativeRevoke=URL.revokeObjectURL.bind(URL);
          URL.createObjectURL=blob=>{const url=nativeURL(blob);objectURLs.set(url,blob);return url};
          URL.revokeObjectURL=url=>{objectURLs.delete(url);nativeRevoke(url)};
          document.addEventListener('click',event=>{
            const link=event.target.closest('a[download]');
            if(link&&objectURLs.has(link.href))window.testDownloads.push(objectURLs.get(link.href));
          });
          const nativeFetch=fetch.bind(window);
          window.fetch=async(url,options={})=>{
            if(!String(url).includes('soniox.com'))return nativeFetch(url,options);
            let result={};
            if(String(url).endsWith('/files')&&options.method==='POST'){window.testPayloads.push(options.body.get('file'));result={id:'file-'+window.testPayloads.length}}
            else if(String(url).endsWith('/transcriptions')&&options.method==='POST'){window.testJobs.push(JSON.parse(options.body));result={id:'job-'+window.testJobs.length}}
            else if(String(url).endsWith('/transcript')){
              const job=window.testJobs[Number(String(url).split('/').at(-2).slice(4))-1];
              const upload=window.testPayloads[Number(job.file_id.slice(5))-1];
              const first=upload.name.startsWith('R-');
              result={tokens:[{text:first?'First clip speech':'Last clip speech',speaker:first?1:2,start_ms:0}]};
            }else if(options.method==='DELETE')window.testDeletes.push(String(url));
            else result={status:'completed'};
            return new Response(JSON.stringify(result));
          };
        </script>`;
        body=(await readFile(join(root,'index.html'),'utf8')).replace('<head>','<head>'+setup);
      }else{const filename=resolve(root,'.'+path);if(!filename.startsWith(root))throw new Error('Invalid fixture path');body=await readFile(filename);}
      response.writeHead(200,{'Cache-Control':'no-store','Content-Type':path==='/'?'text/html':/\.m?js$/.test(path)?'text/javascript':path.endsWith('.css')?'text/css':path.endsWith('.wasm')?'application/wasm':'application/octet-stream'});response.end(body);
    }catch{response.writeHead(404);response.end();}
  });
  await new Promise(resolve=>server.listen(0,'127.0.0.1',resolve));
  const browser=spawn(executable,['--no-sandbox','--headless','--disable-gpu','--no-zygote','--no-first-run','--remote-debugging-pipe',`--user-data-dir=${join(directory,'profile')}`],{stdio:['ignore','ignore','ignore','pipe','pipe']});
  const cdp=protocol(browser);
  try{
    await cdp('Browser.setDownloadBehavior',{behavior:'allow',downloadPath:downloads});
    const {targetId}=await cdp('Target.createTarget',{url:`http://127.0.0.1:${server.address().port}/`});
    const {sessionId}=await cdp('Target.attachToTarget',{targetId,flatten:true});
    await cdp('Emulation.setTimezoneOverride',{timezoneId:'Asia/Tokyo'},sessionId);
    const evaluate=async expression=>{const result=await cdp('Runtime.evaluate',{expression,awaitPromise:true,returnByValue:true},sessionId);assert.equal(result.exceptionDetails,undefined,JSON.stringify(result.exceptionDetails));return result.result.value;};
    for(let i=0;i<100&&!await evaluate("typeof window.testCommand==='function'");i++)await delay(30);
    assert.equal(await evaluate("typeof window.testCommand==='function'"),true);
    await evaluate(`(async()=>{
      if (!document.getElementById('awake').checked || document.getElementById('audioEnhancement').checked) throw new Error('Wrong startup defaults');
      document.getElementById('speakers').checked=false;
      const transfer=new DataTransfer();
      for(const [path,name] of [['last.mp3','2026-10-25 201948.mp3'],['silent.wav','R-00041_2610251511_SVOS.WAV'],['first.wav','R-00040_2610251509_SVOS.WAV']])
        transfer.items.add(new File([await(await fetch('/'+path)).blob()],name,{type:path.endsWith('.mp3')?'audio/mpeg':'audio/wav'}));
      const input=document.getElementById('secondaryFiles');input.files=transfer.files;input.dispatchEvent(new Event('change'));
    })()`);
    const prompt=await evaluate(`({open:document.getElementById('secondaryDialog').open,only:document.getElementById('secondaryTranscribeOnly').checked,download:document.getElementById('secondaryWithDownload').checked})`);
    assert.deepEqual(prompt,{open:true,only:false,download:true});assert.equal(modelLoads,0);
    assert.equal(await evaluate("document.getElementById('secondarySileroThreshold').value"),'0.025');
    // Keep the multi-file regression at the legacy threshold, where its
    // silent fixture is reliably rejected. A page reload restores the app default.
    await evaluate(`document.getElementById('secondarySileroThreshold').defaultValue='0.30';
      document.getElementById('secondarySileroThreshold').value='0.30';
      document.getElementById('secondaryApply').click()`);
    for(let i=0;i<600&&!await evaluate("document.getElementById('transcript').value.includes('Last clip speech')&&!document.getElementById('secondaryRec').disabled");i++)await delay(40);
    const state=await evaluate(`({text:document.getElementById('transcript').value,status:document.getElementById('message').textContent,downloads:window.testDownloads.length,uploads:window.testPayloads.length,jobs:window.testJobs,speakers:document.getElementById('speakers').checked,deletes:window.testDeletes.length,drive:window.testDriveUploads.length,confirmation:document.getElementById('secondarySummary').textContent})`);
    assert.equal(state.uploads,2,state.status);assert.equal(state.downloads,1);assert.equal(state.jobs.length,2);assert.ok(state.jobs.every(job=>job.enable_speaker_diarization));assert.equal(state.speakers,true);assert.equal(state.deletes,4);assert.equal(state.drive,0);
    assert.match(state.text,/^secondary rec - 2026-10-25_15-09-00-000_to_2026-10-25_20-19-48-000_VAD-/);
    assert.match(state.text,/15:09[^]*Speaker 1: First clip speech[^]*15:11[^]*\[No speech detected\.\][^]*20:19:48[^]*\(20:19:(?:49|5\d)\) Speaker 2: Last clip speech/);
    assert.match(state.confirmation,/Merge 3 secondary audio files from 2026-10-25 15:09 to 2026-10-25 20:19:48/);assert.equal(modelLoads,1,'one model load must serve the whole batch');
    for(let i=0;i<100&&!(await readdir(downloads)).some(name=>name.endsWith('.wav'));i++)await delay(30);
    const files=(await readdir(downloads)).filter(name=>name.endsWith('.wav'));assert.equal(files.length,1);assert.match(files[0],/^secondary rec - 2026-10-25_15-09-00_to_20-19-48_/);
    const check=await evaluate(`(async()=>{
      const {prepareAudio}=await import('./js/audio-import.mjs?v=20261203-secondary4');
      const parsed=await prepareAudio(window.testDownloads[0]);
      const a=new Uint8Array(await parsed.file.slice(44).arrayBuffer());
      const b=new Uint8Array(await new Blob(window.testPayloads.map(file=>file.slice(44))).arrayBuffer());
      const context=new OfflineAudioContext(1,1,16000),decoded=await context.decodeAudioData(await window.testDownloads[0].arrayBuffer());
      return {same:a.length===b.length&&a.every((v,i)=>v===b[i]),duration:decoded.duration,ranges:parsed.secondary.ranges.length,channels:decoded.numberOfChannels};
    })()`);
    assert.equal(check.same,true);assert.ok(check.ranges>=2);assert.equal(check.channels,1);assert.ok(check.duration>5&&check.duration<20);
    await evaluate("document.getElementById('secondaryFiles').dispatchEvent(new Event('change'));document.getElementById('secondaryClose').click()");
    assert.equal(await evaluate('window.testPayloads.length'),2);assert.equal(modelLoads,1);
    // The other mode must use the same real VAD/STT pipeline, without another
    // Blob URL or browser download, and no duplicate provider job.
    await evaluate("document.getElementById('secondaryFiles').dispatchEvent(new Event('change'));document.getElementById('secondaryTranscribeOnly').click()");
    assert.deepEqual(await evaluate(`({only:document.getElementById('secondaryTranscribeOnly').checked,download:document.getElementById('secondaryWithDownload').checked})`),{only:true,download:false});
    await evaluate("document.getElementById('secondaryApply').click()");
    for(let i=0;i<600&&!await evaluate("window.testPayloads.length===4&&!document.getElementById('secondaryRec').disabled");i++)await delay(40);
    const second=await evaluate(`({uploads:window.testPayloads.length,jobs:window.testJobs.length,downloads:window.testDownloads.length,drive:window.testDriveUploads.length,deletes:window.testDeletes.length,text:document.getElementById('transcript').value})`);
    assert.equal(second.uploads,4);assert.equal(second.jobs,4);assert.equal(second.downloads,1);assert.equal(second.drive,0);assert.equal(second.deletes,8);
    assert.match(second.text,/15:09[^]*First clip speech[^]*20:19[^]*Last clip speech/);assert.equal(modelLoads,2);
    assert.equal((await readdir(downloads)).filter(name=>name.endsWith('.wav')).length,1);
    // Opt in for a later batch and choose only translations. The finished TXT
    // keeps its title; Drive receives only the combined text.
    await evaluate(`document.getElementById('secondaryFiles').dispatchEvent(new Event('change'));
      document.getElementById('secondaryTranscribeOnly').click();document.getElementById('secondaryAutoExport').click();
      document.getElementById('secondaryExportOriginal').click();document.getElementById('secondaryExportTemp').click();
      document.getElementById('secondaryExportTranslations').click();document.getElementById('secondaryApply').click()`);
    for(let i=0;i<600&&!await evaluate("window.testDriveUploads.length===1&&!document.getElementById('secondaryRec').disabled");i++)await delay(40);
    const exported=await evaluate(`({auth:window.testDriveAuth,uploads:window.testDriveUploads,text:document.getElementById('transcript').value,downloads:window.testDownloads.length,jobs:window.testJobs.length})`);
    assert.equal(exported.auth.length,1);assert.equal(exported.auth[0].interactive,true);
    assert.equal(exported.uploads.length,1);assert.equal(exported.uploads[0].text,exported.text);
    assert.deepEqual(exported.uploads[0].options.folders,['translations']);
    assert.equal(exported.uploads[0].options.account.homeAccountId,'fixture-account');assert.equal(exported.uploads[0].options.interactive,false);
    assert.match(exported.uploads[0].options.name,/^secondary rec - .*_VAD-.*\.txt$/);
    assert.equal(exported.downloads,1);assert.equal(exported.jobs,6);
    // Reimport plus another real Silero pass preserves the source sections.
    const reimport=await evaluate(`(async()=>{
      const {prepareManualAudio}=await import('./js/manual-vad.mjs?v=20261203-secondary4');
      const result=await prepareManualAudio(window.testDownloads[0]);
      return {sources:result.secondary.sources.map(s=>s.time),ranges:result.secondary.ranges.length,bytes:result.file.size};
    })()`);
    assert.deepEqual(reimport.sources,['15:09','15:11','20:19:48']);assert.ok(reimport.ranges>=2);assert.ok(reimport.bytes>44);
    // With no Soniox key, download-only must still run real VAD and retain the
    // existing text while making no new provider or Drive request.
    await evaluate(`window.confirm=()=>true;document.getElementById('clear').click();
      window.previousSecondaryText=document.getElementById('transcript').value;
      document.getElementById('speakers').checked=false;
      document.getElementById('secondaryFiles').dispatchEvent(new Event('change'));
      document.getElementById('secondaryDownloadOnly').click()`);
    assert.deepEqual(await evaluate(`({action:document.getElementById('secondaryApply').textContent,exportDisabled:document.getElementById('secondaryAutoExport').disabled,only:document.getElementById('secondaryDownloadOnly').checked})`),
      {action:'Merge and download',exportDisabled:true,only:true});
    await evaluate("document.getElementById('secondaryApply').click()");
    for(let i=0;i<600&&!await evaluate("window.testDownloads.length===2&&!document.getElementById('secondaryRec').disabled");i++)await delay(40);
    const local=await evaluate(`(async()=>{
      const {readSecondary}=await import('./js/secondary-sections.mjs?v=20261203-secondary4');
      const parsed=await readSecondary(window.testDownloads[1]);
      return {downloads:window.testDownloads.length,jobs:window.testJobs.length,drive:window.testDriveUploads.length,
        auth:window.testDriveAuth.length,textUnchanged:document.getElementById('transcript').value===window.previousSecondaryText,
        speakers:document.getElementById('speakers').checked,sources:parsed.secondary.sources.map(s=>s.time),ranges:parsed.secondary.ranges.length};
    })()`);
    assert.equal(local.downloads,2);assert.equal(local.jobs,6);assert.equal(local.drive,1);assert.equal(local.auth,1);
    assert.equal(local.textUnchanged,true);assert.equal(local.speakers,false);
    assert.deepEqual(local.sources,['15:09','15:11','20:19:48']);assert.ok(local.ranges>=2);

    // Measure with a custom Silero threshold and no Soniox key. Compare the
    // total and each source duration with a WAV using the same threshold.
    await evaluate(`(()=>{
      const byId=id=>document.getElementById(id);
      byId('secondaryFiles').dispatchEvent(new Event('change'));
      byId('secondaryThresholdTip').previousElementSibling.focus();
      if(getComputedStyle(byId('secondaryThresholdTip')).display==='none') throw new Error('Missing focus tooltip');
      byId('secondaryDurationOnly').click();
      byId('secondarySileroThreshold').value='0.237';
      byId('secondaryApply').click();
    })()`);
    for(let i=0;i<400&&await evaluate("document.getElementById('secondaryRec').disabled");i++)await delay(30);
    const measured=await evaluate(`({text:document.getElementById('transcript').value, downloads:window.testDownloads.length,
      jobs:window.testJobs.length, drive:window.testDriveUploads.length})`);
    const [totalLine, blank, firstLine, silentLine, lastLine, ...extraLines]=measured.text.split('\n');
    assert.match(totalLine,/^Total: 00:00:\d{2}\.\d{3}$/);
    assert.equal(blank,'');
    assert.match(firstLine,/^R-00040_2610251509_SVOS\.WAV — 00:00:\d{2}\.\d{3}$/);
    assert.equal(silentLine,'R-00041_2610251511_SVOS.WAV — 00:00:00.000');
    assert.match(lastLine,/^2026-10-25 201948\.mp3 — 00:00:\d{2}\.\d{3}$/);
    assert.deepEqual(extraLines,[]);
    assert.deepEqual([measured.downloads,measured.jobs,measured.drive],[2,6,1]);
    await evaluate(`(()=>{
      const byId=id=>document.getElementById(id);
      byId('secondaryFiles').dispatchEvent(new Event('change'));
      byId('secondaryDownloadOnly').click();byId('secondarySileroThreshold').value='0.237';
      byId('secondaryApply').click();
    })()`);
    for(let i=0;i<400&&await evaluate("document.getElementById('secondaryRec').disabled");i++)await delay(30);
    const downloadedDuration=await evaluate(`(async()=>{
      const {readSecondary}=await import('./js/secondary-sections.mjs');
      const {secondary:{sampleRate,sources,ranges}}=await readSecondary(window.testDownloads[2]);
      const durations=sources.map(()=>0);
      for(const [,length,source] of ranges) durations[source]+=length;
      return durations.map(samples=>1000*samples/sampleRate);
    })()`);
    const totalDownloaded=downloadedDuration.reduce((sum, ms)=>sum+ms,0);
    assert.ok(totalDownloaded>5000);
    const outputMs=line=>Math.round(1000*Number(line.slice(-6)));
    assert.equal(Math.round(totalDownloaded),outputMs(totalLine));
    [firstLine,silentLine,lastLine].forEach((line,index)=>
      assert.ok(Math.abs(outputMs(line)-downloadedDuration[index])<=1,line));

    // The single-file result keeps its original one-line format.
    await evaluate(`(()=>{
      const byId=id=>document.getElementById(id), input=byId('secondaryFiles');
      const transfer=new DataTransfer();
      transfer.items.add([...input.files].find(file=>file.name.startsWith('R-00041')));
      input.files=transfer.files;input.dispatchEvent(new Event('change'));
    })()`);
    for(let i=0;i<100&&!await evaluate("document.getElementById('secondaryDialog').open");i++)await delay(20);
    await evaluate(`document.getElementById('secondaryDurationOnly').click();
      document.getElementById('secondaryApply').click()`);
    for(let i=0;i<400&&await evaluate("document.getElementById('secondaryRec').disabled");i++)await delay(30);
    assert.equal(await evaluate("document.getElementById('transcript').value"),'00:00:00.000');
    assert.equal(await evaluate("document.getElementById('transcribeRetained').hidden"),true);

    // Feed an actual Secondary rec download back through the same button.
    // The original sections and clock offsets must survive in the new WAV.
    await evaluate(`(()=>{
      const byId=id=>document.getElementById(id), input=byId('secondaryFiles');
      const transfer=new DataTransfer();
      transfer.items.add(window.testDownloads[0]);
      input.files=transfer.files;input.dispatchEvent(new Event('change'));
    })()`);
    for(let i=0;i<100&&!await evaluate("document.getElementById('secondaryDialog').open");i++)await delay(20);
    assert.equal(await evaluate("document.getElementById('secondaryDialog').open"),true);
    await evaluate(`(()=>{
      const byId=id=>document.getElementById(id), detector=byId('secondaryDetector');
      detector.value='none';detector.dispatchEvent(new Event('change'));
      byId('secondaryDownloadOnly').click();byId('secondaryApply').click();
    })()`);
    for(let i=0;i<400&&await evaluate("document.getElementById('secondaryRec').disabled");i++)await delay(30);
    const reselected=await evaluate(`(async()=>{
      const {readSecondary}=await import('./js/secondary-sections.mjs');
      const [original,again]=await Promise.all([0,3].map(index=>readSecondary(window.testDownloads[index])));
      return {original:original.secondary,again:again.secondary,jobs:window.testJobs.length};
    })()`);
    assert.deepEqual(reselected.again,{...reselected.original,vad:false});
    assert.equal(reselected.jobs,6);

    // Two consecutive files, two overlapping keep ranges and no Soniox key.
    // Exercise the real crop controls and audio preparation at the WAV-to-MP3 boundary.
    await evaluate(`(async()=>{
      const input=document.getElementById('secondaryFiles'), transfer=new DataTransfer();
      for(const [path,name,type] of [['last.mp3','2026-12-14 10-00-02.mp3','audio/mpeg'],
        ['silent.wav','2026-12-14 10-00-00.wav','audio/wav']]) {
        const audio=await(await fetch('/'+path)).blob();
        transfer.items.add(new File([audio],name,{type}));
      }
      input.files=transfer.files;input.dispatchEvent(new Event('change'));
    })()`);
    for(let i=0;i<100&&!await evaluate("document.getElementById('secondaryDialog').open");i++)await delay(20);
    const rangeDefaults=await evaluate(`(()=>{
      const byId=id=>document.getElementById(id);
      byId('secondaryAddRange').click();byId('secondaryAddRange').click();
      const today=new Date(), expected=[today.getFullYear(),today.getMonth()+1,today.getDate()].map((n,i)=>String(n).padStart(i?2:4,'0')).join('-');
      const rows=[...byId('secondaryCropRows').children];
      const dates=rows.flatMap(row=>[...row.querySelectorAll('[type=date]')]);
      const defaults=dates.length===4 && dates.every(input=>input.value===expected);
      for(const input of dates)input.value='2026-12-14';
      for(const [index,[from,to]] of [['10:00:01','10:00:03'],['10:00:02','10:00:04']].entries()){
        rows[index].querySelector('[data-crop=fromTime]').value=from;
        const end=rows[index].querySelector('[data-crop=toTime]');end.value=to;end.dispatchEvent(new Event('input',{bubbles:true}));
      }
      return defaults;
    })()`);
    assert.equal(rangeDefaults,true);
    for(let i=0;i<100&&!await evaluate("document.getElementById('secondaryCropSelection').textContent.includes('00:00:03')");i++)await delay(25);
    assert.match(await evaluate("document.getElementById('secondaryCropSelection').textContent"),/2 of 2 files.*00:00:03/);
    await evaluate(`(()=>{
      const byId=id=>document.getElementById(id),detector=byId('secondaryDetector');
      detector.value='none';detector.dispatchEvent(new Event('change'));
      byId('secondaryDownloadOnly').click();byId('secondaryApply').click();
    })()`);
    for(let i=0;i<400&&await evaluate("document.getElementById('secondaryRec').disabled");i++)await delay(30);
    const croppedRanges=await evaluate(`(async()=>{
      const {readSecondary}=await import('./js/secondary-sections.mjs');
      return (await readSecondary(window.testDownloads[4])).secondary.ranges;
    })()`);
    assert.deepEqual(croppedRanges,[[0,16000,0,16000],[16000,32000,1,0]]);

    // Capture hum locally, reload, then send a filtered crop without loading
    // either detector. The test tone has opposite polarity in stereo.
    await evaluate(`(async()=>{
      const transfer=new DataTransfer();
      transfer.items.add(new File([await (await fetch('/hum.wav')).blob()],'hum.wav',{type:'audio/wav'}));
      const input=document.getElementById('humFile');
      input.files=transfer.files;input.dispatchEvent(new Event('change'));
    })()`);
    for(let i=0;i<100&&!await evaluate("document.getElementById('humStatus').textContent.includes('50 Hz')");i++)await delay(30);
    assert.equal(await evaluate("localStorage.getItem('whisper-clone:hum-notch:v1')"),'50');
    await cdp('Page.reload',{},sessionId);
    for(let i=0;i<100&&!await evaluate("window.testPayloads?.length === 0 && document.getElementById('humStatus')?.textContent.includes('50 Hz')");i++)await delay(40);
    assert.match(await evaluate("document.getElementById('humStatus').textContent"),/Hum saved!.*50 Hz/);
    const modelsLoaded=modelLoads;
    await evaluate(`(async()=>{
      const transfer=new DataTransfer();
      transfer.items.add(new File([await (await fetch('/hum.wav')).blob()],'2026-12-10_09-48-20_to_14-09-12_(24m42s).wav',{type:'audio/wav'}));
      const input=document.getElementById('secondaryFiles');
      input.files=transfer.files;input.dispatchEvent(new Event('change'));
    })()`);
    for(let i=0;i<100&&!await evaluate("document.getElementById('secondaryDialog').open");i++)await delay(20);
    await evaluate(`(()=>{
      const byId=id=>document.getElementById(id);
      if(byId('secondaryRemoveHum').checked || byId('secondaryRemoveHum').disabled) throw new Error('Incorrect hum default');
      byId('secondaryRemoveHum').checked=true;
      byId('secondaryDetector').value='none';byId('secondaryDetector').dispatchEvent(new Event('change'));
      if(!byId('secondarySensitivity').disabled) throw new Error('Unexpected sensitivity in No VAD');
      byId('secondaryCropStart').value='00:01.500';byId('secondaryCropEnd').value='00:03.500';
      byId('secondaryApply').click();
    })()`);
    for(let i=0;i<300&&!await evaluate("window.testPayloads.length===1&&!document.getElementById('secondaryRec').disabled");i++)await delay(40);
    const filtered=await evaluate(`(async()=>{
      const uploaded=window.testPayloads[0], download=window.testDownloads[0];
      const {wavFormat}=await import('./js/file-audio.mjs');
      const [{sampleRate,channels,size,start},{size:downloadSize,start:downloadStart}]=await Promise.all([wavFormat(uploaded),wavFormat(download)]);
      const at=48000*4, tail=new Int16Array(await uploaded.slice(start+at,start+size).arrayBuffer());
      const a=new Uint8Array(await uploaded.slice(start,start+size).arrayBuffer());
      const b=new Uint8Array(await download.slice(downloadStart,downloadStart+downloadSize).arrayBuffer());
      return {sampleRate,channels,seconds:size/(sampleRate*channels*2),peak:tail.reduce((max,sample)=>Math.max(max,Math.abs(sample)),0),
        same:a.length===b.length&&a.every((value,index)=>value===b[index]),text:document.getElementById('transcript').value};
    })()`);
    assert.deepEqual({sampleRate:filtered.sampleRate,channels:filtered.channels,seconds:filtered.seconds,same:filtered.same},
      {sampleRate:48000,channels:2,seconds:2,same:true});
    assert.ok(filtered.peak<=2,`Residual hum peak: ${filtered.peak}`);
    assert.match(filtered.text,/_No-VAD-0m2s\.txt[^]*2026-12-10 09:48:20 — [^\n]*\n\n\(09:48:21\) Speaker 2: Last clip speech/);
    assert.equal(modelLoads,modelsLoaded);assert.equal(fireRedLoads,0);

    // After reload the untouched threshold must run the local duration mode.
    await evaluate(`(async()=>{
      const transfer=new DataTransfer();
      transfer.items.add(new File([await (await fetch('/first.wav')).blob()],'R-00040_2610251509_SVOS.WAV',{type:'audio/wav'}));
      const input=document.getElementById('secondaryFiles');
      input.files=transfer.files;input.dispatchEvent(new Event('change'));
    })()`);
    for(let i=0;i<100&&!await evaluate("document.getElementById('secondaryDialog').open");i++)await delay(20);
    assert.equal(await evaluate("document.getElementById('secondarySileroThreshold').value"),'0.025');
    await evaluate(`document.getElementById('secondaryDurationOnly').click();
      document.getElementById('secondaryApply').click()`);
    for(let i=0;i<400&&await evaluate("document.getElementById('secondaryRec').disabled");i++)await delay(30);
    const defaultDuration=await evaluate(`({text:document.getElementById('transcript').value,
      downloads:window.testDownloads.length, jobs:window.testJobs.length})`);
    assert.match(defaultDuration.text,/^00:00:\d{2}\.\d{3}$/);
    assert.ok(Number(defaultDuration.text.slice(6))>0);
    assert.deepEqual([defaultDuration.downloads,defaultDuration.jobs],[1,1]);
    assert.equal(modelLoads,modelsLoaded+1);

    // The review action reuses the exact retained samples. Cancelling causes
    // no work and preserves the duration report for the next attempt.
    const reviewed=await evaluate(`(()=>{
      const byId=id=>document.getElementById(id);
      const button=byId('transcribeRetained');button.click();
      return {visible:!button.hidden,open:byId('secondaryDialog').open,
        processingHidden:byId('secondaryProcessingOptions').hidden,transcribe:byId('secondaryTranscribeOnly').checked};
    })()`);
    assert.deepEqual(reviewed,{visible:true,open:true,processingHidden:true,transcribe:true});
    await evaluate("document.getElementById('secondaryCancel').click()");
    assert.equal(await evaluate("document.getElementById('transcript').value"),defaultDuration.text);
    assert.equal(await evaluate('window.testJobs.length'),1);
    await evaluate(`(()=>{
      const byId=id=>document.getElementById(id);
      byId('transcribeRetained').click();byId('secondaryWithDownload').click();
      byId('secondaryAutoExport').click();byId('secondaryExportOriginal').click();
      byId('secondaryApply').click();
    })()`);
    for(let i=0;i<400&&await evaluate("document.getElementById('secondaryRec').disabled");i++)await delay(30);
    const reused=await evaluate(`(async()=>{
      const {readSecondary}=await import('./js/secondary-sections.mjs');
      const saved=await readSecondary(window.testDownloads[1]);
      const sent=new Uint8Array(await window.testPayloads[1].slice(44).arrayBuffer());
      const wav=new Uint8Array(await saved.file.slice(44).arrayBuffer());
      return {jobs:window.testJobs.length,hidden:document.getElementById('transcribeRetained').hidden,
        durationMs:Math.round(wav.length/2*1000/saved.secondary.sampleRate),
        same:sent.length===wav.length&&sent.every((value,index)=>value===wav[index]),
        text:document.getElementById('transcript').value,exported:window.testDriveUploads};
    })()`);
    assert.equal(modelLoads,modelsLoaded+1,'review transcription must never load a second detector');
    assert.deepEqual([reused.jobs,reused.hidden,reused.same],[2,true,true]);
    assert.equal(reused.durationMs,Math.round(Number(defaultDuration.text.slice(6))*1000));
    assert.match(reused.text,/Speaker 1: First clip speech/);
    assert.equal(reused.exported.length,1);assert.equal(reused.exported[0].text,reused.text);
    assert.deepEqual(reused.exported[0].options.folders,['temp']);

    // When test copies of the pinned assets are available, exercise FireRed
    // with its real runtime and model without an external network dependency.
    if(!fireRedFixtures)return;
    await evaluate(`(async()=>{
      const transfer=new DataTransfer();
      transfer.items.add(new File([await (await fetch('/first.wav')).blob()],'R-00040_2610251509_SVOS.WAV',{type:'audio/wav'}));
      const input=document.getElementById('secondaryFiles');
      input.files=transfer.files;input.dispatchEvent(new Event('change'));
    })()`);
    for(let i=0;i<100&&!await evaluate("document.getElementById('secondaryDialog').open");i++)await delay(20);
    await evaluate(`(()=>{
      const byId=id=>document.getElementById(id);
      byId('secondaryDetector').value='firered';byId('secondaryDetector').dispatchEvent(new Event('change'));
      byId('secondarySensitivity').value='1';
      byId('secondaryTranscribeOnly').click();byId('secondaryApply').click();
    })()`);
    for(let i=0;i<400&&await evaluate("document.getElementById('secondaryRec').disabled");i++)await delay(40);
    const fireRed=await evaluate(`({uploads:window.testPayloads.length,text:document.getElementById('transcript').value,
      status:document.getElementById('message').textContent})`);
    assert.equal(fireRed.uploads,3,fireRed.status);assert.match(fireRed.text,/Speaker 1: First clip speech/);
    assert.equal(fireRedLoads,1);assert.equal(modelLoads,modelsLoaded+1);
  }finally{
    await cdp('Browser.close').catch(()=>{});browser.kill();await new Promise(resolve=>server.close(resolve));
    await rm(directory,{recursive:true,force:true,maxRetries:5,retryDelay:100});
  }
});

