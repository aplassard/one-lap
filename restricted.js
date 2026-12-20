// Rows represent two moves through one fixed stem pair. The two variable
// boards use the same permutations as Figure 3 in networks.tex.
(() => {
  'use strict';
  const root = document.querySelector('#restricted');
  const get = selector => root.querySelector(selector);
  const modes = [...root.querySelectorAll('[data-mode]')];
  const switches = [...root.querySelectorAll('[data-swap]')];
  const base = [1, 0, 3, 2, 5, 4];
  const names = 'ABCDEF';
  const options = [[...base], [1, 2, 4, 0, 5, 3], [3, 2, 5, 4, 0, 1]];
  let mode = 1, bits = 0;
  const tried = new Set();
  const svg = get('#lab-svg');

  function draw(order) {
    const y = i => 44 + 49*i;
    const edges = (q,solid) => q.map((j,i) => {
      if (!solid && j === order[i]) return '';
      const target = y(base.indexOf(j));
      const path = 'M38 '+y(i)+' C103 '+y(i)+' 125 '+target+' 190 '+target;
      return (solid ? '<path class="halo" d="'+path+'"/>' : '') +
        '<path class="'+(solid?'on':'off')+'" d="'+path+'"/>';
    }).join('');
    const labels = base.map((j,i) =>
      '<circle cx="34" cy="'+y(i)+'" r="16"/><text x="34" y="'+y(i)+'">'+names[i]+'</text>'+
      '<circle cx="194" cy="'+y(i)+'" r="16"/><text x="194" y="'+y(i)+'">'+names[j]+'</text>').join('');
    svg.innerHTML = '<text class="minor" x="34" y="11">From</text><text class="minor" x="194" y="11">Next</text>'+
      edges(order.map((v,i)=>v===base[i]?options[mode][i]:base[i]),false)+edges(order,true)+labels;
    svg.setAttribute('aria-label',order.map((j,i)=>names[i]+' goes to '+names[j]).join(', '));
  }

  function render() {
    tried.add(bits);
    const order = base.map((j,i) => {
      const change = mode === 2 ? bits : mode === 1 && (bits & ([1,3].includes(i)?1:2));
      return change ? options[mode][i] : j;
    });
    draw(order);
    const seen = new Set(), loops = [];
    for (let i=0; i<6; i++) {
      if (seen.has(i)) continue;
      const path = [];
      let v = i;
      while (!seen.has(v)) {
        seen.add(v);
        path.push(names[v]);
        v = order[v];
      }
      loops.push(path);
    }
    get('#lab-orders').replaceChildren(...loops.map(path => {
      const row = document.createElement('div');
      row.textContent = [...path,path[0]].join(' → ');
      return row;
    }));
    const solved = loops.length === 1;
    get('#lab-count').textContent = solved ? '1 loop' : loops.length+' loops';
    get('#lab-status').textContent = mode===0 ? 'One partner per port. The three loops are locked.' :
      solved ? 'One lap! All 9 tracks in 12 moves.' :
      mode===2 && tried.size===2 ? 'Both wirings tried. Neither joins all six switches.' :
      loops.length+' loops · '+tried.size+' of '+(mode===1?4:2)+' wirings tried';
    get('.restricted-yard').classList.toggle('success',solved);
    switches.forEach((b,i) => {
      b.hidden = i===2 ? mode!==2 : mode!==1;
      b.setAttribute('aria-pressed', String(Boolean(bits & (i===1 ? 2 : 1))));
    });
    modes.forEach((b,i) => b.setAttribute('aria-pressed',String(i===mode)));
    get('#lab-reset').disabled = tried.size===1;
  }
  function start(i) {mode=i;bits=0;tried.clear();render()}
  modes.forEach((b,i)=>b.addEventListener('click',()=>start(i)));
  switches.forEach((b,i)=>b.addEventListener('click',()=>{bits^=i===1?2:1;render()}));
  get('#lab-reset').addEventListener('click',()=>start(mode));
  render();
})();
