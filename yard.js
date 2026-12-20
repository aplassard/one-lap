(()=>{
  const root=document.getElementById('one-lap-yard');
  const get=s=>root.querySelector(s);
  const field=get('.oy-field'),base=get('.oy-base'),overlay=get('.oy-overlay'),pins=get('#oy-ports');
  const play=get('#oy-play'),undo=get('#oy-undo'),out=get('#oy-result'),detail=get('#oy-state');
  const motion=matchMedia('(prefers-reduced-motion: reduce)');
  const games=new Map(),levels=Array.from(root.querySelectorAll('[data-count]'));
  const S='http://www.w3.org/2000/svg';
  const paper='var(--background)',ink='var(--rail)',pass='var(--lap)',miss='var(--unused)';
  let n=2,g,selected=-1,w=0,H,h,top,step,pt,joints,roads,buttons,lap,trip,total,train,frame=0,elapsed=0,clock=0,complete=false;
  const row=p=>Math.floor(p/6),side=p=>Math.floor(p/3)%2,kind=p=>p%3;
  const exit=p=>p-kind(p)+(kind(p)===1?0:1);
  const dist=(a,b)=>Math.hypot(a[0]-b[0],a[1]-b[1]);
  function put(parent,tag,attr={}){
    const node=document.createElementNS(S,tag);
    for(const [k,v] of Object.entries(attr))node.setAttribute(k,v);
    parent.append(node);return node;
  }
  const path=(parent,d,color,size,extra={})=>put(parent,'path',{d,stroke:color,'stroke-width':size,fill:'none','stroke-linecap':'round','stroke-linejoin':'round',...extra});
  function exchange(m,a,b){
    const u=m[a],v=m[b];m[a]=v;m[v]=a;m[b]=u;m[u]=b;
  }
  function initial(count){
    const m=Array.from({length:3*count},(_,i)=>i+(side(i)?-3:3));
    if(count===6)exchange(m,6,7);
    return {m,history:[],par:({2:1,4:2,6:4})[count]};
  }
  // Ignore transient states and count undirected edges only once per orbit.
  function findLap(){
    const m=g.m,used=new Set();let best={arr:[],tracks:new Set()};
    for(let p=0;p<m.length;p++){
      if(used.has(p))continue;
      const seen=[],pos=new Map();let x=p;
      while(!used.has(x)){used.add(x);pos.set(x,seen.length);seen.push(x);x=m[exit(x)]}
      if(!pos.has(x))continue;
      const arr=seen.slice(pos.get(x)),tracks=new Set(arr.map(i=>Math.min(i,m[i])));
      if(tracks.size>best.tracks.size)best={arr,tracks};
    }
    return best;
  }
  function soften(points){
    const a=[];
    for(const q of points){
      if(a.length&&dist(a.at(-1),q)<.05)continue;
      if(a.length>1){
        const r=a.at(-2),s=a.at(-1);
        if((r[0]===s[0]&&s[0]===q[0])||(r[1]===s[1]&&s[1]===q[1])){
          if((s[0]-r[0])*(q[0]-s[0])+(s[1]-r[1])*(q[1]-s[1])<0)return null;
          a.pop();
        }
      }
      a.push(q);
    }
    if(a.length<2)return null;
    let d='M'+a[0];
    for(let i=1;i<a.length-1;i++){
      const l=a[i-1],r=a[i+1],z=a[i],rad=Math.min(44,dist(l,z)*.48,dist(r,z)*.48);
      const approach=q=>z.map((v,j)=>v+(q[j]-v)*rad/dist(q,z));
      d+=' L'+approach(l)+' Q'+z+' '+approach(r);
    }
    return d+' L'+a.at(-1);
  }
  function lanes(i){
    const [x,y]=pt[i],cy=step*(row(i)+.5),s=side(i)?-1:1,flip=kind(i)-1;
    const outer=side(i)?w-top*.48:top*.48;
    const v=flip?outer:w/2;
    const options=[{a:[v,y],v:true},{a:[v+s*10,y],v:true}];
    for(const dir of (flip?[flip]:[-1,1])){
      for(const shift of [0,11])options.push({a:[x,cy+dir*(h+top*.65-shift)],v:false});
    }
    return options;
  }
  // Port labels also report their exact mate. Routing chooses an elbow path
  // that favours clearances around other ends. Crossings are never switches.
  function route(i,j,occupied){
    const a=pt[i],b=pt[j],dx=Math.abs(a[0]-b[0]),dy=Math.abs(a[1]-b[1]);
    let best=Infinity,line=null;
    function consider(points,discount=0){
      let value=discount+points.length*7;
      for(let k=1;k<points.length;k++){
        const p=points[k-1],q=points[k],axis=p[0]===q[0]?1:0,other=1-axis;
        const lo=Math.min(p[axis],q[axis]),hi=Math.max(p[axis],q[axis]),z=p[other];
        value+=hi-lo;
        if(value>=best)return;
        for(let l=0;l<pt.length;l++){
          if(l===i||l===j)continue;
          const r=pt[l],gap=Math.max(Math.abs(z-r[other]),lo-r[axis],r[axis]-hi);
          if(gap<26)value+=(26-gap)*110;
        }
        for(const r of joints){
          const gap=Math.max(Math.abs(z-r[other]),lo-r[axis],r[axis]-hi);
          if(gap<16)value+=(16-gap)*32;
        }
        for(const o of occupied){
          if(o.axis===axis){
            const overlap=Math.min(hi,o.hi)-Math.max(lo,o.lo);
            if(overlap>0&&Math.abs(o.z-z)<9)value+=overlap*20;
          }else if(o.z>lo&&o.z<hi&&z>o.lo&&z<o.hi)value+=55;
        }
      }
      if(value>=best)return;
      const d=soften(points);if(!d)return;
      best=value;line={points,d};
    }
    if(Math.floor(i/3)!==Math.floor(j/3)&&(dx<.1||dy<.1)&&!(row(i)===row(j)&&side(i)!==side(j)&&kind(i)!==1))consider([a,b],-22);
    const ls=lanes(i),rs=lanes(j);
    for(const u of ls)for(const v of rs){
      if(u.v!==v.v)consider([a,u.a,u.v?[u.a[0],v.a[1]]:[v.a[0],u.a[1]],v.a,b]);
      else if(u.v){
        if(u.a[0]===v.a[0])consider([a,u.a,v.a,b]);
        else for(const y of [(a[1]+b[1])/2,step*(row(i)+1),step*row(j)])
          if(y>8&&y<H-8)consider([a,u.a,[u.a[0],y],[v.a[0],y],v.a,b]);
      }else{
        if(u.a[1]===v.a[1])consider([a,u.a,v.a,b]);
        else for(const x of [w/2,top*.5,w-top*.5])consider([a,u.a,[x,u.a[1]],[x,v.a[1]],v.a,b]);
      }
    }
    if(!line)line={points:[a,b],d:'M'+a+' L'+b};
    for(let k=1;k<line.points.length;k++){
      const p=line.points[k-1],q=line.points[k],axis=p[0]===q[0]?1:0;
      occupied.push({axis,z:p[1-axis],lo:Math.min(p[axis],q[axis]),hi:Math.max(p[axis],q[axis])});
    }
    return line.d;
  }
  function draw(){
    w=Math.max(1,Math.floor(field.getBoundingClientRect().width));
    h=n===2?Math.min(82,Math.max(50,.145*w)):Math.min(48,Math.max(37,.084*w));
    top=n===2?Math.min(88,Math.max(57,w*.15)):Math.min(55,Math.max(44,.093*w));
    step=2*(h+top);H=n*step/2;
    field.style.height=H+'px';
    for(const svg of [base,overlay]){svg.setAttribute('viewBox',[0,0,w,H].join(' '));svg.replaceChildren()}
    pt=g.m.map((_,i)=>[w*(side(i)?1:0)+(side(i)?-1:1)*w*(kind(i)===1?.393:.183),step*(row(i)+.5)+(kind(i)-1)*h]);
    joints=Array.from({length:n},(_,i)=>[w*(i%2?.723:.277),step*(Math.floor(i/2)+.5)]);
    const occupied=[],pairs=[],m=g.m;
    roads=[];
    for(let i=0;i<m.length;i++)if(i<m[i])pairs.push([i,m[i]]);
    pairs.sort(([a,b],[c,d])=>dist(pt[a],pt[b])-dist(pt[c],pt[d]));
    for(const [i,j] of pairs){
      const active=lap.tracks.has(i);
      let d=route(i,j,occupied);
      if(row(i)===row(j)&&kind(i)===kind(j)&&kind(i)!==1){
        const [x,y]=pt[i],z=pt[j][0],dir=kind(i)-1;
        const extra=top*.76,rad=Math.min(extra,42);
        d='M'+pt[i]+' Q'+x+','+(y+dir*extra)+' '+(x+rad)+','+(y+dir*extra)+' H'+(z-rad)+' Q'+z+','+(y+dir*extra)+' '+pt[j];
      }
      if(Math.floor(i/3)===Math.floor(j/3)&&kind(i)===0&&kind(j)===2){
        const [x,y]=pt[i],z=pt[j][1],ctrl=x+(side(i)?1:-1)*(.195*w);
        d='M'+pt[i]+' C'+ctrl+','+y+' '+ctrl+','+z+' '+pt[j];
      }
      path(base,d,paper,13);
      const node=path(base,d,active?pass:miss,active?7:3,active?{}:{'stroke-dasharray':'6 6'});
      if(active)path(base,d,paper,3,{'stroke-dasharray':'1 7','stroke-linecap':'butt','opacity':.86});
      roads[i]=roads[j]={node,length:node.getTotalLength(),from:i};
    }
    const inners=[];
    for(let i=0;i<n;i++){
      const junction=joints[i],a=3*i,arr=pt[a+2];
      for(const k of [a,a+1,a+2])path(base,'M'+pt[k]+' L'+junction,paper,10);
      for(const k of [a,a+1,a+2])path(base,'M'+pt[k]+' L'+junction,ink,4.5);
      const x=(junction[0]*.64+arr[0]*.36),y=(junction[1]*.64+arr[1]*.36),angle=Math.atan2(junction[1]-arr[1],junction[0]-arr[0])*180/Math.PI;
      put(base,'polygon',{points:'-5,-6 6,0 -5,6',transform:'translate('+x+' '+y+') rotate('+angle+')',fill:ink});
      for(const k of [a,a+1,a+2]){
        const node=path(base,'M'+pt[k]+' L'+junction+' L'+pt[exit(k)],'none',0);
        inners[k]={node,length:node.getTotalLength(),from:k};
      }
    }
    for(const [i,b] of buttons.entries()){
      b.parentElement.style.left=pt[i][0]+'px';b.parentElement.style.top=pt[i][1]+'px';
      const role=['upper branch','stem','lower branch'][kind(i)];
      b.setAttribute('aria-label','Port '+(i+1)+', '+role+', connected to '+(m[i]+1)+', '+(lap.tracks.has(Math.min(i,m[i]))?'used':'missed'));
    }
    base.setAttribute('aria-label','Best repeating lap, arriving at ports '+lap.arr.map(x=>x+1).join(', ')+', then returning to '+(lap.arr[0]+1));
    trip=[];total=0;
    function segment(piece,start){
      const advance=piece.length*(piece===inners[start]?1.15:1);
      trip.push({...piece,reverse:piece.from!==start,start:total,duration:advance});total+=advance;
    }
    for(const i of lap.arr){segment(inners[i],i);segment(roads[exit(i)],exit(i))}
    train=put(overlay,'g',{visibility:'hidden'});
    put(train,'rect',{x:-12,y:-7,width:24,height:14,rx:5,fill:'var(--cab)',stroke:ink,'stroke-width':1.7});
    put(train,'rect',{x:3,y:-4.5,width:5,height:9,rx:1.7,fill:ink});
    put(train,'rect',{x:-8,y:-4,width:7,height:8,rx:1.5,fill:paper,opacity:.84});
    if(elapsed>0&&!complete)locate(elapsed);
  }
  function locate(t){
    const target=Math.min(t,1)*total;
    const a=trip.find(z=>target<z.start+z.duration)||trip.at(-1);
    const u=Math.max(0,Math.min(1,(target-a.start)/a.duration));
    const d=(a.reverse?1-u:u)*a.length;
    const p=a.node.getPointAtLength(d),l=a.node.getPointAtLength(Math.max(0,d-1)),r=a.node.getPointAtLength(Math.min(a.length,d+1));
    train.setAttribute('visibility','visible');
    train.setAttribute('transform','translate('+p.x+' '+p.y+') rotate('+(Math.atan2(r.y-l.y,r.x-l.x)*180/Math.PI+(a.reverse?180:0))+')');
  }
  function stop(){
    if(frame)cancelAnimationFrame(frame);frame=0;
    if(train)train.setAttribute('visibility','hidden');
    elapsed=0;complete=false;play.classList.remove('playing');play.textContent='Run lap';
  }
  function tick(now){
    const duration=Math.max(3200,Math.min(14000,total*6));
    elapsed=Math.min(1,elapsed+Math.max(0,now-clock)/duration);clock=now;
    if(elapsed>=1){
      complete=true;frame=0;play.classList.remove('playing');play.textContent='Replay';
      train.setAttribute('visibility','hidden');return;
    }
    locate(motion.matches?trip.filter((_,i)=>i%2===0).filter(p=>p.start<=elapsed*total).at(-1).start/total:elapsed);
    frame=requestAnimationFrame(tick);
  }
  function status(){
    const hits=lap.tracks.size,num=n*3/2,moves=g.history.length,solved=hits===num;
    root.classList.toggle('success',solved);
    out.textContent=hits+' of '+num+' tracks';
    get('#oy-optimum').textContent = solved ?
      lap.arr.length+' moves · '+(n/2)+(n===2?' track used twice':' tracks used twice')+' · Shortest possible lap' :
      'A full lap takes '+(2*n)+' train moves. This lap takes '+lap.arr.length+'.';
    detail.textContent=moves+(moves===1?' swap':' swaps')+' · Par '+g.par;
    for(let i=0;i<buttons.length;i++){
      buttons[i].setAttribute('aria-pressed',String(i===selected));
      buttons[i].classList.remove('suggest');
    }
    get('#oy-next').hidden=!(solved&&n<6);
    get('#oy-solutions').hidden=!(solved&&n===6);
    const route=lap.arr.concat(lap.arr[0]).map(i=>i+1).join(' → ');
    get('#oy-info').textContent=selected>=0?'End '+(selected+1)+' connects to '+(g.m[selected]+1)+'. Pick another end.':
      solved?(moves===g.par?'Solved at par!':'Every track covered!'):'Arrivals  '+route;
    undo.disabled=moves===0&&selected<0;
    get('#oy-hint').disabled=solved;
  }
  // Theorem 2 and Proposition 3 in Paper I give every target. A complete
  // selection of stem pairs and a cyclic order determine one winning board.
  const targetCache=new Map();
  function targets(){
    if(targetCache.has(n))return targetCache.get(n);
    const results=[],r=Array(n).fill(-1);
    function orders(a,left){
      if(left.length){
        for(const p of left)orders(a.concat(p),left.filter(q=>q!==p));
        return;
      }
      const m=Array(3*n);
      a.forEach((i,k)=>{
        const x=3*r[i],y=3*a[(k+1)%n]+2;
        m[3*i+1]=x+1;m[x]=y;m[y]=x;
      });
      results.push(m);
    }
    function pair(){
      const i=r.indexOf(-1);
      if(i<0){orders([0],Array.from({length:n-1},(_,k)=>k+1));return}
      for(let j=i+1;j<n;j++)if(r[j]===-1){
        r[i]=j;r[j]=i;pair();r[i]=r[j]=-1;
      }
    }
    pair();targetCache.set(n,results);return results;
  }
  function distance(a,b){
    const used=new Set();let count=0;
    for(let i=0;i<a.length;i++)if(!used.has(i)){
      count++;
      let k=i;
      while(!used.has(k)){used.add(k);used.add(a[k]);k=b[a[k]]}
    }
    return a.length/2-count;
  }
  // Prefer the checked Game.lean witness whenever it is still optimal.
  function official(){
    const swaps={2:[[1,6]],4:[[1,12],[3,7]],6:[[1,18],[3,11],[6,8],[9,16]]};
    const board=initial(n).m;
    for(const [a,b] of swaps[n])exchange(board,a-1,b-1);
    return board;
  }
  function hint(){
    stop();selected=-1;status();
    let target=official(),score=distance(g.m,target)*100-1;
    for(const t of targets()){
      let penalty=0;
      for(let i=0;i<t.length;i++)if(i<t[i]&&row(i)!==row(t[i])&&side(i)!==side(t[i]))penalty++;
      const value=distance(g.m,t)*100+penalty;
      if(value<score){score=value;target=t}
    }
    const a=g.m.findIndex((v,i)=>v!==target[i]);
    if(a<0)return;
    const b=g.m[target[a]];
    for(const p of [a,b])buttons[p].classList.add('suggest');
    get('#oy-info').textContent='Try swapping ends '+(a+1)+' and '+(b+1)+'.';
  }
  get('#oy-hint').addEventListener('click',hint);
  get('#oy-reset').addEventListener('click',()=>{games.delete(n);choose(n)});
  get('#oy-next').addEventListener('click',()=>{if(n<6){choose(n+2);levels[n/2-1].focus()}});
  function refresh(){stop();selected=-1;lap=findLap();draw();status()}
  function press(i){
    stop();
    if(selected<0){selected=i;status();return}
    if(selected===i){selected=-1;status();return}
    if(g.m[selected]===i){selected=-1;status();get('#oy-info').textContent='Same track. Pick ends on different tracks.';return}
    g.history.push(g.m.slice());exchange(g.m,selected,i);refresh();
  }
  function choose(count){
    n=count;
    if(!games.has(n))games.set(n,initial(n));
    g=games.get(n);pins.replaceChildren();buttons=[];
    for(let i=0;i<3*n;i++){
      const wrap=document.createElement('div'),b=document.createElement('button');
      wrap.className='oy-pin';b.type='button';b.className='btn tabular-nums';b.textContent=String(i+1);
      b.addEventListener('click',()=>press(i));wrap.append(b);pins.append(wrap);buttons.push(b);
    }
    for(const b of levels)b.setAttribute('aria-pressed',String(Number(b.dataset.count)===n));
    refresh();
  }
  for(const b of levels)b.addEventListener('click',()=>choose(Number(b.dataset.count)));
  undo.addEventListener('click',()=>{
    if(selected<0&&g.history.length)g.m=g.history.pop();
    refresh();
  });
  play.addEventListener('click',()=>{
    if(frame){cancelAnimationFrame(frame);frame=0;play.classList.remove('playing');play.textContent='Resume';return}
    if(complete)stop();
    selected=-1;status();clock=performance.now();play.classList.add('playing');play.textContent='Pause';frame=requestAnimationFrame(tick);
  });
  root.addEventListener('keydown',e=>{if(e.key==='Escape'&&selected!==-1){selected=-1;status()}});
  choose(2);
  new ResizeObserver(()=>{if(Math.floor(field.getBoundingClientRect().width)!==w)draw()}).observe(field);
})();
