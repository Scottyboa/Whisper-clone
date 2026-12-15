import { dateStamp } from './audio.mjs?v=20261203-native-rate';

const clockTime = /^(?:[01]\d|2[0-3]):[0-5]\d$/;

export function createDriveImportPrompt({dialog, paste, zip, apply, close, folders = [], title, importOptions, help,
  dateFields, fromDate, toDate, fromTime, toTime, dateError}) {
  let resolve = null, action = 'import';
  const labels = {import:'Import',export:'Export',clear:'Clear'};
  const chosen = () => folders.filter(folder => folder.input.checked).map(folder => folder.name);
  const showDates = () => action === 'import' && paste.checked;
  const invalidDates = () => {
    if (!showDates()) return '';
    if ([fromDate, toDate].some(input => input.validity?.valid === false)) {
      return 'Enter valid dates.';
    }
    if ([fromTime, toTime].some(input => !input.disabled && input.value && !clockTime.test(input.value))) {
      return 'Enter times in 24-hour HH:MM format, e.g. 14:30.';
    }
    if (fromDate.value && toDate.value && (fromDate.value > toDate.value ||
        (fromDate.value === toDate.value && fromTime.value && toTime.value && fromTime.value > toTime.value))) {
      return 'From must be on or before To.';
    }
    return '';
  };
  const update = () => {
    const selected = (!folders.length || chosen().length > 0) && (action !== 'import' || paste.checked || zip.checked);
    dateFields.hidden = !showDates();
    fromTime.disabled = dateFields.hidden || !fromDate.value;
    toTime.disabled = dateFields.hidden || !toDate.value;
    const error = invalidDates();
    dateError.textContent = error;
    dateError.hidden = !error;
    apply.disabled = selected && !!error;
    apply.textContent = selected ? labels[action] : 'Exit';
    apply.classList.toggle('primary', selected);
  };
  const finish = value => {
    const done = resolve; resolve = null;
    dialog.close(); done?.(value);
  };
  paste.addEventListener('change', update); zip.addEventListener('change', update);
  for (const input of [fromDate, toDate, fromTime, toTime]) input.addEventListener('input', update);
  folders.forEach(folder => folder.input.addEventListener('change', update));
  apply.addEventListener('click', () => {
    const names = chosen();
    if ((folders.length && !names.length) || (action === 'import' && !paste.checked && !zip.checked)) { finish(null); return; }
    if (invalidDates()) return;
    const dateRange = showDates() && (fromDate.value || toDate.value) ? {from:fromDate.value,to:toDate.value} : null;
    if (dateRange && fromDate.value && fromTime.value) dateRange.fromTime = fromTime.value;
    if (dateRange && toDate.value && toTime.value) dateRange.toTime = toTime.value;
    finish({paste:paste.checked,zip:zip.checked,...(folders.length ? {folders:names} : {}),...(dateRange ? {dateRange} : {})});
  });
  close.addEventListener('click', () => finish(null));
  dialog.addEventListener('cancel', event => { event.preventDefault(); finish(null); });
  dialog.addEventListener('close', () => { const done=resolve;resolve=null;done?.(null); });
  return (mode = 'import') => {
    if (resolve) return Promise.resolve(null);
    if (!labels[mode]) return Promise.resolve(null);
    action = mode;
    if (title) title.textContent = `${labels[action]} ${action === 'export' ? 'to' : 'from'} OneDrive`;
    if (importOptions) importOptions.hidden = action !== 'import';
    if (help) help.textContent = action === 'import' ? 'Selected folders are combined into COMPLETE.txt. Inserting replaces the current transcript.' :
      action === 'export' ? 'Save the current text to each selected folder.' : 'Only TXT files directly inside the selected folders are cleared. Confirmation follows.';
    folders.forEach((folder, index) => { folder.input.checked = index === 0; });
    fromDate.value = toDate.value = action === 'import' ? dateStamp(new Date()) : '';
    fromTime.value = toTime.value = '';
    paste.checked = true; zip.checked = true; update();
    return new Promise(done => { resolve=done;dialog.showModal();apply.focus(); });
  };
}
