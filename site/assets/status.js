// Fills status.md from status.json, which scripts/lead/status_json.py writes at deployment.
{
const esc=v=>String(v??"").replace(/[&<>"']/g,c=>({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c]));
const $=id=>document.getElementById(id);
const rows=(id,a,f,empty)=>{$(id).innerHTML=a&&a.length?a.map(f).join(""):`<tr><td colspan="3">${empty}</td></tr>`};
const cols=["var(--ok)","var(--def)","var(--todo)","var(--pend)"],names=["proved","definitions","without proof","incomplete definitions"];
const gh="https://github.com/jxi24/DISFact/pull/";
fetch("../status.json",{cache:"no-store"}).then(r=>{if(!r.ok)throw 0;return r.json()}).then(s=>{
 $("f-proved").textContent=s.totals.proved;$("f-def").textContent=s.totals.def;
 $("f-sorry").textContent=s.totals.sorry;$("f-todo").textContent=s.totals["TODO-def"];
 $("asof").textContent=`Commit ${s.main} of main, updated ${s.generated}.`;
 $("bars").innerHTML=s.chapters.map(([n,...v])=>{v=v.map(x=>+x||0);const tot=v.reduce((a,b)=>a+b,0)||1;
  return `<div class="bar"><span>${esc(n)}</span><span class="track" role="img" aria-label="${esc(n)}: ${v.map((x,i)=>x+" "+names[i]).join(", ")}">${v.map((x,i)=>x?`<i style="width:${(100*x/tot).toFixed(2)}%;background:${cols[i]}" title="${x} ${names[i]}"></i>`:"").join("")}</span><span class="num">${tot}</span></div>`}).join("");
 rows("open",s.open_items,o=>`<tr><td><b>${esc(o.id)}</b></td><td>${esc(o.status)}</td><td>${esc(o.note)}</td></tr>`,"None.");
 rows("blk",s.blockers,b=>`<tr><td><b>${esc(b.id)}</b></td><td>${esc(b.summary)}</td></tr>`,"No open blockers.");
 rows("prs",s.prs,p=>`<tr><td><a href="${gh}${+p.number}">#${esc(p.number)}</a>${p.draft?" (draft)":""}</td><td>${esc(p.title)}</td><td>${esc(p.checks)}</td></tr>`,"No open pull requests.");
 rows("merged",s.merged,m=>`<tr><td><a href="${gh}${+m.number}">#${esc(m.number)}</a></td><td>${esc(m.title)}</td><td>${esc(m.date)}</td></tr>`,"None.");
}).catch(()=>{$("asof").textContent="The live data could not be loaded."});
}
