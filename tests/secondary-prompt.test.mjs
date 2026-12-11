import test from 'node:test';
import assert from 'node:assert/strict';
import { createSecondaryPrompt } from '../js/secondary-prompt.mjs';
const defaultProcessing = {processing:{detector:'silero', sileroThreshold:.025}};
function element() {
  return {checked:false,textContent:'',open:false,listeners:new Map(),classList:{toggle(){}},
    addEventListener(type,fn){this.listeners.set(type,fn);},fire(type,event){return this.listeners.get(type)?.(event);},
    showModal(){assert.equal(this.open,false);this.open=true;},close(){this.open=false;this.fire('close');},focus(){},setAttribute(){}};
}
function setup() {
  const nodes=Object.fromEntries(['dialog','summary','title','processingOptions','localOutputs','help','transcribe','download','downloadOnly','durationOnly','autoExport','exportOptions','exportError',
    'cropOptions','cropStart','cropEnd','cropError','detector','sensitivity','sensitivityLabel','sileroControls','sileroThreshold','thresholdError','removeHum','humLabel',
    'apply','cancel','close'].map(name=>[name,element()]));
  nodes.folders=['Transcripts','translations','temp'].map(name=>({name,input:element(),defaultChecked:name!=='translations'}));
  nodes.sileroThreshold.defaultValue = '0.025';
  return {...nodes,prompt:createSecondaryPrompt(nodes)};
}
test('Secondary rec defaults to VAD plus WAV download plus transcription and returns one chosen mode',async()=>{
  const h=setup(),pending=h.prompt('3 selected files');
  assert.equal(h.dialog.open,true);assert.equal(h.summary.textContent,'3 selected files');
  assert.equal(h.transcribe.checked,false);assert.equal(h.download.checked,true);assert.equal(h.apply.textContent,'Merge and transcribe');
  h.apply.fire('click');assert.deepEqual(await pending,{download:true,...defaultProcessing});assert.equal(h.dialog.open,false);
  const next=h.prompt('Next batch');h.transcribe.checked=true;h.transcribe.fire('change');
  assert.equal(h.download.checked,false);h.apply.fire('click');assert.deepEqual(await next,{download:false,...defaultProcessing});
});
test('checkboxes remain mutually exclusive and no selected mode turns the action into Exit',async()=>{
  const h=setup(),pending=h.prompt('Files');
  h.transcribe.checked=true;h.transcribe.fire('change');assert.equal(h.download.checked,false);
  h.download.checked=true;h.download.fire('change');assert.equal(h.transcribe.checked,false);
  h.download.checked=false;h.download.fire('change');assert.equal(h.apply.textContent,'Exit');
  h.apply.fire('click');assert.equal(await pending,null);
});
test('Cancel, close, Escape and page disposal resolve without work and reopening restores the default',async()=>{
  for(const action of ['cancel','close','escape','dispose','native-close']){
    const h=setup(),pending=h.prompt('Files');h.transcribe.checked=true;h.transcribe.fire('change');
    if(action==='escape'){let prevented=false;h.dialog.fire('cancel',{preventDefault(){prevented=true;}});assert.equal(prevented,true);}
    else if(action==='dispose')h.prompt.cancel();
    else if(action==='native-close')h.dialog.close();
    else h[action].fire('click');
    assert.equal(await pending,null);assert.equal(h.dialog.open,false);
    const reopened=h.prompt('Again');assert.equal(h.transcribe.checked,false);assert.equal(h.download.checked,true);h.cancel.fire('click');await reopened;
  }
});
test('a duplicate prompt does not replace the pending selection or start a second operation',async()=>{
  const h=setup(),first=h.prompt('First');assert.equal(await h.prompt('Second'),null);assert.equal(h.summary.textContent,'First');
  h.apply.fire('click');assert.deepEqual(await first,{download:true,...defaultProcessing});
});

test('a late close event from the previous prompt cannot cancel a newly opened prompt',async()=>{
  const h=setup(),first=h.prompt('First');h.apply.fire('click');await first;
  const second=h.prompt('Second');h.dialog.fire('close');
  assert.equal(h.dialog.open,true);h.transcribe.checked=true;h.transcribe.fire('change');h.apply.fire('click');
  assert.deepEqual(await second,{download:false,...defaultProcessing});
});

test('automatic export is opt-in for either mode and snapshots the selected destinations',async()=>{
  for(const download of [true,false]){
    const h=setup(),pending=h.prompt('Files');
    assert.equal(h.autoExport.checked,false);assert.equal(h.autoExport.disabled,false);assert.equal(h.exportOptions.hidden,true);
    assert.ok(h.folders.every(folder=>folder.input.disabled));
    if(!download){h.transcribe.checked=true;h.transcribe.fire('change');}
    h.autoExport.checked=true;h.autoExport.fire('change');
    assert.equal(h.exportOptions.hidden,false);assert.ok(h.folders.every(folder=>!folder.input.disabled));
    assert.deepEqual(h.folders.filter(folder=>folder.input.checked).map(folder=>folder.name),['Transcripts','temp']);
    h.folders[0].input.checked=false;h.folders[1].input.checked=true;h.folders[1].input.fire('change');
    h.apply.fire('click');const result=await pending;
    assert.deepEqual(result,{download,exportFolders:['translations','temp'],...defaultProcessing});
    const next=h.prompt('Next batch');assert.equal(h.autoExport.checked,false);assert.equal(h.exportOptions.hidden,true);
    assert.equal(h.apply.disabled,false);assert.deepEqual(result.exportFolders,['translations','temp']);
    h.cancel.fire('click');await next;
  }
});

test('export with no destinations cannot start; disabling export restores the ordinary workflow',async()=>{
  const h=setup(),pending=h.prompt('Files');let finished=false;pending.then(()=>{finished=true;});
  h.autoExport.checked=true;h.autoExport.fire('change');
  for(const folder of h.folders){folder.input.checked=false;folder.input.fire('change');}
  assert.equal(h.apply.disabled,true);assert.match(h.exportError.textContent,/Choose at least one/);
  h.apply.fire('click');await Promise.resolve();assert.equal(finished,false);assert.equal(h.dialog.open,true);
  h.folders[1].input.checked=true;h.folders[1].input.fire('change');assert.equal(h.apply.disabled,false);
  assert.equal(h.exportError.textContent,'');
  h.autoExport.checked=false;h.autoExport.fire('change');h.apply.fire('click');
  assert.deepEqual(await pending,{download:true,...defaultProcessing});
});

test('export alone cannot start processing and Cancel never returns export destinations',async()=>{
  const h=setup(),pending=h.prompt('Files');h.autoExport.checked=true;h.autoExport.fire('change');
  h.download.checked=false;h.download.fire('change');assert.equal(h.autoExport.disabled,true);
  assert.equal(h.exportOptions.hidden,true);assert.equal(h.apply.textContent,'Exit');
  h.apply.fire('click');assert.equal(await pending,null);
  const next=h.prompt('Next');h.autoExport.checked=true;h.autoExport.fire('change');h.cancel.fire('click');assert.equal(await next,null);
});

test('WAV download only excludes transcription and clears automatic export, including invalid folder choices',async()=>{
  const h=setup(),pending=h.prompt('Files');h.autoExport.checked=true;h.autoExport.fire('change');
  h.folders.forEach(folder=>{folder.input.checked=false;folder.input.fire('change');});assert.equal(h.apply.disabled,true);
  h.downloadOnly.checked=true;h.downloadOnly.fire('change');
  assert.equal(h.download.checked,false);assert.equal(h.transcribe.checked,false);
  assert.equal(h.autoExport.checked,false);assert.equal(h.autoExport.disabled,true);
  assert.equal(h.exportOptions.hidden,true);assert.ok(h.folders.every(folder=>folder.input.disabled));
  assert.equal(h.apply.disabled,false);assert.equal(h.exportError.textContent,'');assert.equal(h.apply.textContent,'Merge and download');
  h.apply.fire('click');assert.deepEqual(await pending,{download:true,transcribe:false,...defaultProcessing});
  const next=h.prompt('Next');assert.equal(h.downloadOnly.checked,false);assert.equal(h.download.checked,true);
  assert.equal(h.autoExport.disabled,false);h.cancel.fire('click');await next;
});

test('all three processing modes exclude each other and download-only cancellation starts nothing',async()=>{
  for(const mode of ['transcribe','download','downloadOnly']){
    const h=setup(),pending=h.prompt('Files');
    for(const name of ['downloadOnly',mode]){h[name].checked=true;h[name].fire('change');}
    for(const name of ['transcribe','download','downloadOnly'])assert.equal(h[name].checked,name===mode);
    if(mode==='downloadOnly')assert.equal(h.autoExport.disabled,true);
    else assert.equal(h.autoExport.disabled,false);
    h[mode].checked=false;h[mode].fire('change');assert.equal(h.apply.textContent,'Exit');
    h.apply.fire('click');assert.equal(await pending,null);
  }
  const h=setup(),pending=h.prompt('Files');h.downloadOnly.checked=true;h.downloadOnly.fire('change');
  h.cancel.fire('click');assert.equal(await pending,null);
});

test('cropping starts at the whole WAV, validates the bounds and resets for the next selection',async()=>{
  const h=setup(),format={sampleRate:16000,align:2,size:16000*2*502};
  const full=h.prompt('One WAV',format);
  assert.equal(h.cropOptions.hidden,false);
  assert.equal(h.cropStart.value,'00:00');
  assert.equal(h.cropEnd.value,'08:22');
  h.apply.fire('click');assert.deepEqual(await full,{download:true,...defaultProcessing});

  const cropped=h.prompt('One WAV',format);
  h.cropEnd.value='08:23';h.cropEnd.fire('input');
  assert.equal(h.apply.disabled,true);
  assert.match(h.cropError.textContent,/within the WAV duration/);
  h.apply.fire('click');assert.equal(h.dialog.open,true);
  h.cropStart.value='00:30.125';h.cropStart.fire('input');
  h.cropEnd.value='07:50';h.cropEnd.fire('input');
  assert.equal(h.apply.disabled,false);
  h.downloadOnly.checked=true;h.downloadOnly.fire('change');
  h.apply.fire('click');
  assert.deepEqual(await cropped,{download:true,transcribe:false,wavCrop:{startFrame:482000,endFrame:7520000,sampleRate:16000},...defaultProcessing});
  const next=h.prompt('Other selection');assert.equal(h.cropOptions.hidden,true);
  h.apply.fire('click');assert.deepEqual(await next,{download:true,...defaultProcessing});
});

test('hum removal needs a saved frequency, stays opt-in and works with every detector', async () => {
  const h = setup();
  const noProfile = h.prompt('Files');
  assert.equal(h.removeHum.disabled, true);
  h.apply.fire('click');
  assert.deepEqual(await noProfile, {download:true,...defaultProcessing});
  for (const detector of ['silero', 'firered', 'none']) {
    const pending = h.prompt('Files', undefined, 50);
    assert.equal(h.removeHum.disabled, false);
    assert.equal(h.removeHum.checked, false);
    assert.equal(h.detector.value, 'silero');
    h.detector.value = detector;
    h.detector.fire('change');
    assert.equal(h.sensitivityLabel.hidden, detector !== 'firered');
    assert.equal(h.sileroControls.hidden, detector !== 'silero');
    h.sensitivity.value = '2';
    h.removeHum.checked = true;
    h.apply.fire('click');
    assert.deepEqual(await pending, {download:true,
      processing:{detector, ...(detector === 'firered' ? {sensitivity:2} : {}),
        ...(detector === 'silero' ? {sileroThreshold:.025} : {}), humFrequency:50}});
  }
});

test('Silero uses a decimal threshold, validates it and accepts both decimal separators', async () => {
  const h = setup(), pending = h.prompt('Files');
  assert.equal(h.sileroThreshold.value, '0.025');
  for (const value of ['', '0', '-0.1', '1.01', 'text', '0.2.2']) {
    h.sileroThreshold.value = value;
    h.sileroThreshold.fire('input');
    assert.equal(h.apply.disabled, true);
  }
  h.sileroThreshold.value = '0,237';
  h.sileroThreshold.fire('input');
  assert.equal(h.apply.disabled, false);
  h.apply.fire('click');
  assert.deepEqual(await pending, {download:true, processing:{detector:'silero', sileroThreshold:.237}});
});

test('duration only forces Silero and releases the detector when switching outputs', async () => {
  const h = setup(), pending = h.prompt('Files', undefined, 50);
  h.detector.value = 'firered';
  h.detector.fire('change');
  h.durationOnly.checked = true;
  h.durationOnly.fire('change');
  assert.equal(h.detector.value, 'silero');
  assert.equal(h.detector.disabled, true);
  assert.equal(h.autoExport.disabled, true);
  assert.equal(h.download.checked, false);
  assert.equal(h.apply.textContent, 'Measure duration');
  h.downloadOnly.checked = true;
  h.downloadOnly.fire('change');
  assert.equal(h.detector.disabled, false);
  h.durationOnly.checked = true;
  h.durationOnly.fire('change');
  h.removeHum.checked = true;
  h.sileroThreshold.value = '.17';
  h.apply.fire('click');
  assert.deepEqual(await pending, {download:false, transcribe:false, durationOnly:true,
    processing:{detector:'silero', sileroThreshold:.17, humFrequency:50}});
});

test('retained audio prompt offers transcription outputs and uses the existing export folders', async () => {
  const h=setup(), pending=h.prompt('Retained audio',undefined,50,{prepared:true});
  assert.equal(h.title.textContent,'Transcribe retained audio');
  assert.equal(h.processingOptions.hidden,true);assert.equal(h.localOutputs.hidden,true);
  assert.equal(h.transcribe.checked,true);assert.equal(h.download.checked,false);assert.equal(h.autoExport.checked,false);
  h.download.checked=true;h.download.fire('change');
  h.autoExport.checked=true;h.autoExport.fire('change');
  h.apply.fire('click');assert.deepEqual(await pending,{download:true,exportFolders:['Transcripts','temp']});
  const reopened=h.prompt('New files');
  assert.equal(h.processingOptions.hidden,false);assert.equal(h.localOutputs.hidden,false);
  h.cancel.fire('click');assert.equal(await reopened,null);
});

