// Call from a click/tap handler: Safari requires an active user gesture.
export async function copyText(text) {
  try {
    if (navigator.clipboard?.writeText) {
      await navigator.clipboard.writeText(text);
      return;
    }
  } catch { /* Try selection-based copying if clipboard access is denied. */ }

  const active = document.activeElement;
  const selection = document.getSelection();
  const ranges = selection ? Array.from({length:selection.rangeCount}, (_, i) => selection.getRangeAt(i).cloneRange()) : [];
  const fieldSelection = active && typeof active.selectionStart === 'number'
    ? [active.selectionStart, active.selectionEnd, active.selectionDirection] : null;
  const scrollX = window.scrollX, scrollY = window.scrollY;
  const fieldScroll = active ? [active.scrollLeft, active.scrollTop] : null;
  const field = document.createElement('textarea');
  field.value = text;
  // A readonly, rendered field supports iOS selection without opening its keyboard.
  field.readOnly = true;
  field.style.cssText = 'position:fixed;top:0;left:0;width:1px;height:1px;padding:0;border:0;opacity:0;font-size:16px;';
  document.body.append(field);
  try {
    field.focus({preventScroll:true});
    field.select();
    field.setSelectionRange(0, text.length);
    if (!document.execCommand('copy')) throw new Error('Clipboard copy was blocked.');
  } finally {
    field.remove();
    active?.focus({preventScroll:true});
    if (fieldSelection) active.setSelectionRange(...fieldSelection);
    if (selection) {
      selection.removeAllRanges();
      for (const range of ranges) selection.addRange(range);
    }
    if (fieldScroll) { active.scrollLeft = fieldScroll[0]; active.scrollTop = fieldScroll[1]; }
    window.scrollTo(scrollX, scrollY);
  }
}
