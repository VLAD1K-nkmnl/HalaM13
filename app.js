(function(){
"use strict";
var CFG=window.ROTACE_CONFIG||{};
var LS_DAY="rotace_day_v2", LS_LANG="rotace_lang_v1", LS_CACHE="rotace_cache_v1_";
var S=null, VER=0, PROFILE=null, ROLE=null, USEK=null, USEKNAME="";
var sb=null, saveTimer=null, dirty=false, saving=false, pendingSum=[], pendingDay="", statusKey="";
var boot="loading", bootErr="", loginErr="", loginBusy=false;
var MSGS=[], CONTACTS=[], USERS=null, AUDIT=null, NEWCODE=null, jFilter={day:"",who:""};
var cur=null;
var LANG=null; try{LANG=localStorage.getItem(LS_LANG);}catch(e){}
var langChosen=!!(LANG&&LANGS[LANG]);
if(!langChosen){var nl=(navigator.language||"").slice(0,2);LANG=LANGS[nl]?nl:"cs";}
var sheet=null; // open bottom sheet
var readonly=true;
var GROLE=null, USEKS=null, MISTRI=null, HUBNEW={name:"",mistrs:{A:"",B:"",C:""},nm:{}}, NEWCODES=[], HUBERR="", loginTab="usek", LS_LAST="hala_last_usek";
function isBoss(){return GROLE==="admin"||GROLE==="mistr"}
function usekKey(s){return String(s||"").toLowerCase().replace(/úsek|usek|усик|участок|ділянка/g,"").replace(/[^a-z0-9.]/g,"").replace(/^\.+|\.+$/g,"")}
function canEdit(){return ROLE==="mistr"||ROLE==="partak"}
function isMistr(){return ROLE==="mistr"}

/* ---------- i18n ---------- */
var K30={hour:1,range:1,hours_in_shift:1,hours_new:1,pz_len1:1,left_from:1,t_res_from:1};
function T(k,v){if(K30[k]&&typeof S!=="undefined"&&S&&S.slotMin===30)k+="30";var e=I18N[k];var s=e?(e[LANG]||e.en||k):k;if(v)for(var x in v)s=s.split("{"+x+"}").join(v[x]);return s}
var DEF_GROUP={"Электрика":"g_el","Допка":"g_dop"};
function gname(l){return DEF_GROUP[l.name]?T(DEF_GROUP[l.name]):l.name}

/* ---------- helpers ---------- */
function $(s){return document.querySelector(s)}
function esc(s){return String(s==null?"":s).replace(/[&<>"]/g,function(c){return{"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;"}[c]})}
function uid(p){return p+Math.random().toString(36).slice(2,8)}
function find(arr,id){for(var i=0;i<arr.length;i++)if(arr[i].id===id)return arr[i];return null}
function person(id){return find(S.people,id)}
function pos(id){return find(S.positions,id)}
function loop(id){return find(S.loops,id)}
function skillName(id){var s=find(S.skills,id);return s?s.name:"?"}
function can(p,ps){return !!(p&&ps&&p.skills.indexOf(ps.skill)>=0)}
function sortedDays(){if(!S)return [];return S.days.slice().sort(function(a,b){return a.date<b.date?-1:a.date>b.date?1:0})}
function dayBy(date){for(var i=0;i<S.days.length;i++)if(S.days[i].date===date)return S.days[i];return null}
function iso(d){return d.getFullYear()+"-"+String(d.getMonth()+1).padStart(2,"0")+"-"+String(d.getDate()).padStart(2,"0")}
function parse(s){var a=s.split("-");return new Date(+a[0],+a[1]-1,+a[2])}
function wd(d){return T("wd").split(",")[d.getDay()]}
function fmt(s){var d=parse(s);return wd(d)+" "+String(d.getDate()).padStart(2,"0")+"."+String(d.getMonth()+1).padStart(2,"0")+"."+d.getFullYear()}
function fmtShort(s){var d=parse(s);return wd(d)+" "+String(d.getDate()).padStart(2,"0")+"."+String(d.getMonth()+1).padStart(2,"0")}
function nextWork(s){var d=parse(s);do{d.setDate(d.getDate()+1)}while(d.getDay()===0||d.getDay()===6);return iso(d)}
function mod(a,n){return ((a%n)+n)%n}
function toast(t){var el=$("#toast");if(!el)return;el.textContent=t;el.classList.add("show");clearTimeout(el._t);el._t=setTimeout(function(){el.classList.remove("show")},1800)}
// rotation times of a shift: boundaries on full hours (or half hours), the big break cut out,
// pieces shorter than half a step glued to the neighbour: 21:48–23:00, 23–0, 0–1, 1–2:15, 2:45–4, 4–5, 5–5:48
function shiftSegs(sl,sm){
  var S0=tmin(sl.start),E0=S0+mod(tmin(sl.end)-S0,1440),P0=S0+mod(tmin(sl.pause)-S0,1440),out=[];
  if(!(P0>S0&&P0+30<E0))P0=null;
  function block(a,b){var cuts=[a];for(var x=Math.floor(a/sm)*sm+sm;x<b;x+=sm)cuts.push(x);cuts.push(b);
    var seg=[];for(var i=0;i<cuts.length-1;i++)seg.push([cuts[i],cuts[i+1]]);
    for(var j=0;j<seg.length&&seg.length>1;){if(seg[j][1]-seg[j][0]<sm/2){if(j===0){seg[1][0]=seg[0][0];seg.splice(0,1)}else{seg[j-1][1]=seg[j][1];seg.splice(j,1)}}else j++}
    return seg}
  if(P0===null)return block(S0,E0);
  return block(S0,P0).concat(block(P0+30,E0));
}
function hourLabel(h){
  var lbl=T("hour",{n:h+1});
  var cd0=currentDay(),sl0=cd0&&S.schedule&&slotInfo(dSlot(CREW,cd0)),st0=sl0?sl0.start:S.startTime;
  if(!st0)return lbl;
  function t(x){x=mod(x,1440);return Math.floor(x/60)+":"+String(x%60).padStart(2,"0")}
  var sm=S.slotMin||60;
  if(sl0){var sg=shiftSegs(sl0,sm)[h];if(sg)return lbl+"<br><span class=\"mute\">"+t(sg[0])+"–"+t(sg[1])+"</span>"}
  var p=st0.split(":"),m=(+p[0])*60+(+p[1]||0)+h*sm;
  return lbl+"<br><span class=\"mute\">"+t(m)+"–"+t(m+sm)+"</span>";
}
function noteOf(d,pid,h){return (d.notes&&d.notes[pid+'|'+h])||''}
function noteHtml(d,pid,h){var n=noteOf(d,pid,h),z=zavOf(d,pid,h);return (z?'<div class="cnote">🚗 '+esc(z)+'</div>':'')+(n?'<div class="cnote">📝 '+esc(n)+'</div>':'')}
function rangeTxt(x){return x.from===x.to?T("hour",{n:x.from}):T("range",{a:x.from,b:x.to})}

/* ---------- směny A/B/C: shared positions, own people + shifts ---------- */
var CREW="A",CREW_IDS=["A","B","C"],CREW_KEYS=["people","days","seed","outgoing"],SLOT_ORDER=["N","O","R"];
function defSchedule(){return {slots:{N:{start:"21:48",end:"5:48",pause:"2:15"},O:{start:"13:48",end:"21:48",pause:"18:15"},R:{start:"5:48",end:"13:48",pause:"10:15"}},anchor:{week:"2026-11-23",A:"N",B:"R",C:"O"}}}
function prepState(x){if(!x)return x;
  if(!x.crewData){x.crewData={};CREW_IDS.forEach(function(c){x.crewData[c]={}});CREW_KEYS.forEach(function(k){if(x[k]!==undefined){x.crewData.A[k]=x[k]}delete x[k]})}
  CREW_IDS.forEach(function(c){var cd=x.crewData[c]=x.crewData[c]||{};CREW_KEYS.forEach(function(k){if(cd[k]===undefined)cd[k]=k==="seed"?{}:[]})});
  if(!x.schedule)x.schedule=defSchedule();
  CREW_KEYS.forEach(function(k){var ds=Object.getOwnPropertyDescriptor(x,k);if(ds&&!ds.enumerable)return;delete x[k];
    Object.defineProperty(x,k,{configurable:true,enumerable:false,get:function(){return x.crewData[CREW][k]},set:function(v){x.crewData[CREW][k]=v}})});
  return x}
var CREWROLES={A:null,B:null,C:null},CREW_SET=false,BASE="";
function myCrews(){return CREW_IDS.filter(function(c){return CREWROLES[c]})}
function setCrew(c){CREW=c;ROLE=CREWROLES[c]||ROLE;try{localStorage.setItem("hala_crew_"+USEK,c)}catch(e){}cur=null;try{cur=localStorage.getItem(LS_DAY+USEK+c)}catch(e){}}
function dSlot(c,d){return (d&&d.slot)||slotOf(c,d.date)}
var SLOT_ICON={R:"🌅",O:"🌇",N:"🌙"};
function addDayAt(date,slot){var ds=sortedDays(),prev=null;ds.forEach(function(x){if(x.date<date)prev=x});
  var d=prev?newNextDay(prev):ds.length?newNextDay(ds[0]):newFirstDay(date);d.date=date;delete d.slot;if(slot&&slot!==slotOf(CREW,date))d.slot=slot;
  S.days.push(d);cur=date;saveDay();return d}
function viewCal(){
  var cd=currentDay(),today=iso(new Date()),m=sheet.m||(cd?cd.date:today).slice(0,7),y=+m.slice(0,4),mo=+m.slice(5,7)-1,first=new Date(y,mo,1),start=new Date(y,mo,1-((first.getDay()+6)%7));
  var byDate={};S.days.forEach(function(d){byDate[d.date]=d});var canAdd=isMistr();
  var title=first.toLocaleDateString(LANG,{month:"long",year:"numeric"});
  var h='<div class="sheetbg" data-act="closesheet"></div><div class="sheet"><div class="row"><button class="sm" data-act="calm" data-v="-1">◀</button><b class="sp" style="text-align:center;text-transform:capitalize">'+esc(title)+'</b><button class="sm" data-act="calm" data-v="1">▶</button><button class="sm" data-act="closesheet">✕</button></div>';
  if(sheet.add){var dflt=slotOf(CREW,sheet.add);
    h+='<p style="margin:14px 0 4px">'+T("cal_add_q",{d:'<b>'+fmt(sheet.add)+'</b>'})+'</p><div class="mute">'+T("crew_l")+' '+CREW+'</div><div class="slotpick">'+
      ["R","O","N"].map(function(id){var inf=slotInfo(id);return '<button class="'+(id===dflt?"pri":"")+'" data-act="caladd" data-v="'+id+'">'+SLOT_ICON[id]+' '+T("slot_"+id)+(inf?' · '+inf.start+'–'+inf.end:'')+'</button>'}).join("")+
      '<button data-act="calno">'+T("no")+'</button></div></div>';
    return h;
  }
  var wds=T("wd").split(",");h+='<div class="calgrid">'+[1,2,3,4,5,6,0].map(function(i){return '<div class="calw">'+wds[i]+'</div>'}).join("");
  for(var i=0;i<42;i++){var dt=new Date(start.getFullYear(),start.getMonth(),start.getDate()+i);if(i>=35&&dt.getMonth()!==mo)break;
    var ds2=iso(dt),d=byDate[ds2],we=dt.getDay()===0||dt.getDay()===6,sl=d?dSlot(CREW,d):(!we&&ds2>=today?slotOf(CREW,ds2):null);
    h+='<button class="cald'+(dt.getMonth()===mo?'':' out')+(we?' we':'')+(d?' has':(sl?' plan':''))+(cd&&cd.date===ds2?' sel':'')+(ds2===today?' today':'')+'" data-act="cald" data-v="'+ds2+'">'+dt.getDate()+(sl?'<small class="sl'+sl+'">'+T("slotC_"+sl)+'</small>':'')+'</button>'}
  return h+'</div><div class="callegend">'+["R","O","N"].map(function(id){return '<span class="sl'+id+'">'+T("slotC_"+id)+'</span>'}).join("")+'</div><p class="mute" style="margin:0">'+T("cal_plan")+' '+(canAdd?T("cal_hint_add"):T("cal_hint"))+'</p></div>';
}
function mondayOf(s){var d=parse(s);d.setDate(d.getDate()-((d.getDay()+6)%7));return iso(d)}
function slotOf(c,date,sc){sc=sc||S.schedule;var a=sc.anchor,i=SLOT_ORDER.indexOf(a[c]);if(i<0)return "N";var wk=Math.round((parse(mondayOf(date))-parse(mondayOf(a.week)))/6048e5);return SLOT_ORDER[mod(i+wk,3)]}
function tmin(s){var p=String(s||"0:0").split(":");return (+p[0])*60+(+p[1]||0)}
function slotInfo(id,sc){return (sc||S.schedule).slots[id]}
// real start of a shift; a night shift carries the date of the morning it ends
function dayStartMs(c,date,sc,sid){var sl=slotInfo(sid||slotOf(c,date,sc),sc),base=parse(date).getTime();if(!sl)return base;var st=tmin(sl.start),en=tmin(sl.end);return base+st*6e4-(st>en?864e5:0)}
function crewNow(sc){var now=Date.now(),best=null;[0,1].forEach(function(k){var ds=iso(new Date(now+k*864e5));CREW_IDS.forEach(function(c){var sl=slotInfo(slotOf(c,ds,sc),sc);if(!sl)return;var s0=dayStartMs(c,ds,sc),len=mod(tmin(sl.end)-tmin(sl.start),1440)*6e4;if(now>=s0&&now<s0+len)best=c})});return best}
function allShifts(){var out=[];CREW_IDS.forEach(function(c){(S.crewData[c].days||[]).forEach(function(d){out.push({c:c,d:d,t:dayStartMs(c,d.date,null,d.slot)})})});return out.sort(function(a,b){return a.t-b.t})}
function prevShift(d){var t0=dayStartMs(CREW,d.date,null,d.slot),p=null;allShifts().forEach(function(x){if(x.t<t0)p=x});return p}
function zavOf(d,pid,h){return (d.zav&&d.zav[pid+"|"+h])||""}
function lastZav(d,pid){for(var h=(d.hours||7)-1;h>=0;h--){var v=zavOf(d,pid,h);if(v)return {h:h,v:v}}return null}
function everyTxt(p){return p.every>1?T("every_n",{n:p.every}):T("every_1")}
function viewCrewBar(){
  var now=crewNow(),today=iso(new Date());
  return '<div class="crewbar">'+CREW_IDS.map(function(c){if(myCrews().indexOf(c)<0)return "";var sl=slotOf(c,today),inf=slotInfo(sl);
    return '<button class="crewchip'+(c===CREW?" on":"")+'" data-act="crew" data-v="'+c+'"><b>'+T("crew_l")+' '+c+(c===now?' <span class="live">●</span>':'')+'</b><small>'+T("slot_"+sl)+(inf?' '+inf.start+'–'+inf.end:'')+'</small></button>'}).join("")+'</div>';
}
function viewHandIn(d){
  var p=prevShift(d);if(!p)return "";
  var rows=S.positions.filter(function(x){return x.zav}).map(function(x){var lz=lastZav(p.d,x.id);return lz?'<div>🚗 <b>'+esc(x.name)+'</b>: '+esc(lz.v)+' <span class="mute">· '+T("hour",{n:lz.h+1})+' · '+everyTxt(x)+'</span></div>':''}).join("");
  if(!rows&&!p.d.handover)return "";
  return '<div class="card handin"><div class="mute" style="margin-bottom:4px">'+T("prev_shift",{c:p.c,d:fmtShort(p.d.date),s:T("slot_"+dSlot(p.c,p.d))})+'</div>'+rows+(p.d.handover?'<div style="margin-top:6px">📨 '+esc(p.d.handover)+'</div>':'')+'</div>';
}
function viewHandOut(d){return '<div class="card"><h2>📨 '+T("hand_title")+'</h2><textarea id="handIn" rows="2" placeholder="'+T("hand_ph")+'">'+esc(d.handover||"")+'</textarea><button class="pri" style="margin-top:8px" data-act="handsave">'+T("save")+'</button></div>'}
function viewSchedule(){
  var sc=S.schedule,today=iso(new Date()),h='<div class="card"><h2>'+T("sch_title")+'</h2><p class="mute" style="margin:0 0 6px">'+T("sch_hint")+'</p>';
  SLOT_ORDER.forEach(function(id){var s=sc.slots[id];h+='<div class="row" style="margin-top:6px;gap:4px"><b style="min-width:96px">'+T("slot_"+id)+'</b><input type="text" data-slot="'+id+'|start" value="'+esc(s.start)+'" style="width:62px">–<input type="text" data-slot="'+id+'|end" value="'+esc(s.end)+'" style="width:62px"><span>☕</span><input type="text" data-slot="'+id+'|pause" value="'+esc(s.pause)+'" style="width:62px"></div>'});
  h+='<div class="row" style="margin-top:12px;gap:6px"><span class="mute sp">'+T("rot_every")+'</span>'+[60,30].map(function(n){return '<button class="sm'+((S.slotMin||60)===n?" pri":"")+'" data-act="slotmin" data-v="'+n+'">'+T("rot_min",{n:n})+'</button>'}).join("")+'</div><p class="mute" style="margin:4px 0 0">'+T("rot_hint")+'</p>';
  h+='<div class="mute" style="margin-top:12px">'+T("sch_week",{d:fmtShort(mondayOf(today))})+'</div><div class="row" style="gap:8px;margin-top:4px">'+CREW_IDS.map(function(c){var s0=slotOf(c,today);return '<label class="row" style="gap:4px"><b>'+c+'</b><select data-crewslot="'+c+'">'+SLOT_ORDER.map(function(id){return '<option value="'+id+'" '+(id===s0?"selected":"")+'>'+T("slot_"+id)+'</option>'}).join("")+'</select></label>'}).join("")+'</div><p class="mute" style="margin:8px 0 0">'+T("sch_order")+'</p></div>';
  return h;
}
function viewZav(){
  var zp=S.positions.filter(function(x){return x.zav});
  if(!zp.length)return '<div class="card mute">'+T("zav_none")+'</div>';
  var h='<h2 class="sect">'+T("zav_title")+'</h2>';
  allShifts().reverse().slice(0,40).forEach(function(x){var sl=slotInfo(dSlot(x.c,x.d)),rows="";
    for(var hh=0;hh<(x.d.hours||7);hh++){var vals=zp.map(function(p){return zavOf(x.d,p.id,hh)});if(vals.some(Boolean))rows+='<tr><td class="mute">'+(hh+1)+'.</td>'+vals.map(function(v){return '<td class="v">'+esc(v||"")+'</td>'}).join("")+'</tr>'}
    if(!rows&&!x.d.handover)return;
    h+='<div class="card'+(x.c===CREW?' mine':'')+'"><div class="row"><b class="sp">'+fmtShort(x.d.date)+' · '+T("crew_l")+' '+x.c+'</b><span class="mute">'+T("slot_"+dSlot(x.c,x.d))+(sl?' '+sl.start+'–'+sl.end:'')+'</span></div>'+
      (rows?'<table class="zt"><tr><th></th>'+zp.map(function(p){return '<th>'+esc(p.name)+'<br><span class="mute" style="font-weight:400">'+everyTxt(p)+'</span></th>'}).join("")+'</tr>'+rows+'</table>':'')+
      (x.d.handover?'<div style="margin-top:6px">📨 '+esc(x.d.handover)+'</div>':'')+'</div>';
  });
  return h;
}

/* ---------- rotation model ----------
   Each group (loop) has an ordered list of processes. Every hour each person
   moves one process to the right; from the last one they go back to the first.
   If a group has more people than processes, extra "reserve" slots join the loop. */
function posActive(p,d){if(d&&d.posOn&&d.posOn.hasOwnProperty(p.id))return !!d.posOn[p.id];return !!p.active}
function loopPositions(l,d){return l.positions.map(pos).filter(function(p){return p&&posActive(p,d)})}
function present(d,id){var p=person(id);return !!(p&&p.active&&(d.absent||[]).indexOf(id)<0)}
function dayLoop(d,lid){if(!d.loops[lid])d.loops[lid]={people:[],offset:0};return d.loops[lid]}
function inReserve(d,id){return (d.reserve||[]).indexOf(id)>=0}
function isPartak(id){var p=person(id);return !!(p&&p.partak)}
function trainOf(d,id){var m=d.train&&d.train[id];return m&&present(d,id)?m:null}
function effPeople(d,lid){return dayLoop(d,lid).people.filter(function(id){return present(d,id)&&!inReserve(d,id)&&id!==d.partak&&!trainOf(d,id)})}
// trainees following a mentor at hour h: {mentorId:[traineeIds]}
function traineesAt(d,h){var r={};for(var t in (d.train||{})){var mid=d.train[t];if(!present(d,t)||gone(d,t,h)||!present(d,mid))continue;(r[mid]=r[mid]||[]).push(t)}return r}
function trnHtml(list){return list&&list.length?'<div class="trn">🎓 '+list.map(function(id){return esc(person(id)?person(id).name:"?")}).join(", ")+'</div>':''}
function loopModel(d,l){
  var ps=loopPositions(l,d),eff=effPeople(d,l.id),auto=[];
  // more people than processes: extra go to reserve — партяки first, then from the end of the list
  while(eff.length>ps.length){
    var k=-1;for(var i=eff.length-1;i>=0;i--)if(isPartak(eff[i])){k=i;break}
    if(k<0)k=eff.length-1;
    auto.unshift(eff.splice(k,1)[0]);
  }
  return {ps:ps,eff:eff,L:ps.length,reserve:0,auto:auto,off:dayLoop(d,l.id).offset||0,lid:l.id};
}
function gone(d,id,h){if(!id)return false;if(d.leave&&d.leave[id]&&h+1>=d.leave[id])return true;var a=d.away&&d.away[id];return !!(a&&h+1>=a.from&&h+1<=a.to)}
function goneHard(d,id,h){return gone(d,id,h)&&!(d.away&&d.away[id]&&d.away[id].why==='res'&&!(d.leave&&d.leave[id]&&h+1>=d.leave[id]))}
function awayTmp(d,id){return !!(d.away&&d.away[id])}
function fixAt(d,pid,h){var f=d.fix||[];for(var i=f.length-1;i>=0;i--)if(f[i].pos===pid&&f[i].h===h)return f[i];return null}
function extraAt(d,pid,h){var e=d.extras||[];for(var i=e.length-1;i>=0;i--)if(e[i].pos===pid&&h+1>=e[i].from&&h+1<=e[i].to)return e[i];return null}
function autoReserve(d){var r=[];S.loops.forEach(function(l){r=r.concat(loopModel(d,l).auto)});return r}
/* Hour-by-hour: each hour people move to the next process. A process taken by a temporary
   helper is skipped (people go straight to the next one). The person who would have stepped onto
   it waits in "Свободны" and comes back as soon as a process is free again. */
function hourMap(d,m,h){
  var ps=m.ps,n=ps.length,by={},bench=[],from={},away=[],s,hh;
  if(!n)return {by:by,free:[]};
  function occ(p,x){return !!extraAt(d,p.id,x)}
  // a person left on a process by hand: swap inside the circle, so from the next hour
  // everybody (him included) simply continues from where they really stand
  function applyFix(b,x){(d.fix||[]).forEach(function(f){
    if(f.h!==x)return;var P=null;for(var k=0;k<n;k++)if(ps[k].id===f.pos)P=ps[k];
    if(!P||occ(P,x))return;var cur=b[P.id]||null;
    if(!f.id){if(cur){b[P.id]=null;bench.push(cur);from[cur]=ps.indexOf(P)}return}  // cell cleared by hand
    if(!present(d,f.id)||goneHard(d,f.id,x))return;if(cur===f.id)return;
    var q=null;for(var key in b)if(b[key]===f.id)q=key;
    var bi=bench.indexOf(f.id);
    if(q){b[q]=cur;b[P.id]=f.id}
    else if(bi>=0){bench.splice(bi,1);b[P.id]=f.id;if(cur)bench.push(cur)}
    else if(inLoop(f.id)){b[P.id]=f.id;if(cur){bench.push(cur);from[cur]=ps.indexOf(P)}}
  })}
  function inLoop(id){var lo=loopOf(d,id);return !!lo&&lo.lid===m.lid}
  // a waiting person takes the nearest empty process after the place they came from
  function fill(b,x){var rest=[];bench.forEach(function(id){var st=from.hasOwnProperty(id)?from[id]+1:0,done=false;
      for(var j=0;j<n&&!done;j++){var k=(st+j)%n;if(!occ(ps[k],x)&&!b[ps[k].id]){b[ps[k].id]=id;done=true}}
      if(!done)rest.push(id)});bench=rest}
  for(s=0;s<n;s++){var i=mod(s-m.off,m.L),id0=i<m.eff.length?m.eff[i]:null;if(gone(d,id0,0)){if(awayTmp(d,id0)){away.push(id0);from[id0]=s}id0=null}if(occ(ps[s],0)){if(id0){bench.push(id0);from[id0]=s}}else by[ps[s].id]=id0}
  fill(by,0);applyFix(by,0);
  for(hh=1;hh<=h;hh++){
    var nb={};
    bench=bench.filter(function(x){if(gone(d,x,hh)){if(awayTmp(d,x))away.push(x);return false}return true});
    for(s=0;s<n;s++){var id=by[ps[s].id];if(!id)continue;if(gone(d,id,hh)){if(awayTmp(d,id)){away.push(id);from[id]=s}continue}
      var t=(s+1)%n,g=0;
      if(occ(ps[t],hh)&&!occ(ps[t],hh-1)){bench.push(id);from[id]=s;continue}
      while(occ(ps[t],hh)&&g<n){t=(t+1)%n;g++}
      if(g>=n||nb[ps[t].id]){bench.push(id);from[id]=s;continue}
      nb[ps[t].id]=id}
    // people coming back (paragraf, late arrival) take the nearest empty process
    var back=away.filter(function(x){return !gone(d,x,hh)});away=away.filter(function(x){return gone(d,x,hh)});
    bench=back.concat(bench);
    by=nb;fill(by,hh);applyFix(by,hh);
  }
  return {by:by,free:bench.slice()};
}
/* Whole shift hour: people left free in one group (because a helper took their process)
   automatically go to an empty process in another group, if they can do it. */
function dayHour(d,h){
  var r={by:{},cross:{},free:[]},empt=[];
  S.loops.forEach(function(l){var m=loopModel(d,l),hm=hourMap(d,m,h);
    for(var k in hm.by)r.by[k]=hm.by[k];r.free=r.free.concat(hm.free);
    m.ps.forEach(function(p){var fx=fixAt(d,p.id,h);if(!extraAt(d,p.id,h)&&!hm.by[p.id]&&!(fx&&!fx.id))empt.push(p)})});
  if(S.autoFill!==false)empt.forEach(function(p){for(var i=0;i<r.free.length;i++){if(can(person(r.free[i]),p)){r.by[p.id]=r.free.splice(i,1)[0];r.cross[p.id]=1;return}}});
  // cells fixed by hand for one hour: the person who was there swaps with the chosen one for this hour only
  r.fixed={};
  (d.fix||[]).forEach(function(f){
    if(f.h!==h||extraAt(d,f.pos,h))return;
    if(!f.id){r.fixed[f.pos]=1;return}
    if(!present(d,f.id)||goneHard(d,f.id,h))return;
    var cur=r.by[f.pos]||null,q=null;if(cur===f.id){r.fixed[f.pos]=1;return}
    for(var k in r.by)if(r.by[k]===f.id)q=k;
    r.by[f.pos]=f.id;delete r.cross[f.pos];r.fixed[f.pos]=1;
    var fi=r.free.indexOf(f.id);if(fi>=0)r.free.splice(fi,1);
    if(q){r.by[q]=cur;delete r.cross[q];if(cur)r.fixed[q]=1}else if(cur)r.free.push(cur);
  });
  return r;
}
function who(d,m,h,s){if(!m.L)return {id:null};return {id:hourMap(d,m,h).by[m.ps[s].id]||null}}
function loopOf(d,id){for(var k in d.loops){var j=d.loops[k].people.indexOf(id);if(j>=0)return {lid:k,j:j}}return null}
function needSkills(l){var s={};loopPositions(l).forEach(function(p){s[p.skill]=1});return Object.keys(s)}
function missing(p,l){return needSkills(l).filter(function(s){return p.skills.indexOf(s)<0})}

function autoDistribute(d,useSeed){
  S.loops.forEach(function(l){dayLoop(d,l.id).people=[]});
  var placed={};
  if(useSeed&&S.seed){S.loops.forEach(function(l){(S.seed[l.id]||[]).forEach(function(id){var p=person(id);if(p&&p.active&&!placed[id]){dayLoop(d,l.id).people.push(id);placed[id]=1}})})}
  var rest=S.people.filter(function(p){return p.active&&!placed[p.id]});
  var flex=[];
  rest.forEach(function(p){
    var ok=S.loops.filter(function(l){return missing(p,l).length===0});
    if(ok.length===1){dayLoop(d,ok[0].id).people.push(p.id)}
    else flex.push({p:p,ok:ok.length?ok:S.loops});
  });
  flex.forEach(function(f){
    var best=null,bv=1e9;
    f.ok.forEach(function(l){var v=dayLoop(d,l.id).people.length-loopPositions(l).length;if(v<bv){bv=v;best=l}});
    if(best)dayLoop(d,best.id).people.push(f.p.id);
  });
}
function autoPlace(d,p){var best=null,bv=1e9;S.loops.forEach(function(l){if(missing(p,l).length)return;var v=dayLoop(d,l.id).people.length-loopPositions(l,d).length;if(v<bv){bv=v;best=l}});if(!best)best=S.loops[0];if(best)dayLoop(d,best.id).people.push(p.id)}
function newFirstDay(date){var d={date:date,hours:S.hours||7,loops:{},absent:[],reserve:[]};S.loops.forEach(function(l){d.loops[l.id]={people:[],offset:0}});autoDistribute(d,true);return d}
function newNextDay(prev){
  var d={date:nextWork(prev.date),hours:prev.hours,loops:{},absent:[],reserve:[],train:{}};
  for(var tt in (prev.train||{})){var tp=person(tt),mp=person(prev.train[tt]);if(tp&&tp.active&&tp.trainee&&mp&&mp.active)d.train[tt]=prev.train[tt]}
  S.loops.forEach(function(l){var pl=dayLoop(prev,l.id),m=loopModel(prev,l);
    // whoever sat in reserve automatically yesterday goes to the front, so others sit out today
    var sat=m.auto.filter(function(id){return !isPartak(id)});
    var list=sat.concat(pl.people.filter(function(id){return sat.indexOf(id)<0}));
    d.loops[l.id]={people:list.filter(function(id){var p=person(id);return p&&p.active}),offset:m.L?(function(){var o=mod((pl.offset||0)+prev.hours,m.L);if(m.L>1&&o===mod(pl.offset||0,m.L))o=mod(o+1,m.L);return o})():0}});
  // people not placed anywhere (new or re-activated) -> group that needs people
  S.people.forEach(function(p){if(p.active&&!loopOf(d,p.id)){
    var best=null,bv=1e9;S.loops.forEach(function(l){if(missing(p,l).length)return;var v=d.loops[l.id].people.length-loopPositions(l).length;if(v<bv){bv=v;best=l}});
    if(!best)best=S.loops[0];if(best)d.loops[best.id].people.push(p.id);
  }});
  return d;
}


/* ---------- save to the server ---------- */
function cacheState(){try{localStorage.setItem(LS_CACHE+USEK,JSON.stringify({S:S,VER:VER,R:CREWROLES}))}catch(e){}}
function change(msg,sum){
  if(!canEdit())return;
  dirty=true;
  var d=currentDay();pendingDay=d?d.date:"";
  pendingSum.push(sum||msg||T("t_change"));
  cacheState();
  render();if(msg)toast(msg);
  clearTimeout(saveTimer);saveTimer=setTimeout(save,1200);setStatus("st_saving");
}
function save(){
  if(!dirty||!sb||!USEK)return;
  if(saving){clearTimeout(saveTimer);saveTimer=setTimeout(save,600);return}
  saving=true;dirty=false;
  var sum=pendingSum.join(" · ").slice(0,300);pendingSum=[];
  sb.rpc("save_state",{u:USEK,new_data:S,base_version:VER,summary:sum,day:pendingDay,crew:CREW}).then(function(r){
    saving=false;
    if(r.error){
      var m=r.error.message||"";
      if(/conflict/.test(m)){mergeAfterConflict(sum);return}
      if(/forbidden/.test(m)){setStatus("st_saved");toast(T("t_forbidden"));loadState(true);return}
      dirty=true;pendingSum.unshift(sum);setStatus("st_offline");clearTimeout(saveTimer);saveTimer=setTimeout(save,5000);return;
    }
    VER=r.data;BASE=JSON.stringify(S);cacheState();setStatus(dirty?"st_saving":"st_saved");
  },function(){saving=false;dirty=true;pendingSum.unshift(sum);setStatus("st_offline");clearTimeout(saveTimer);saveTimer=setTimeout(save,5000)});
}
// someone else saved in the meantime: keep their changes, put ours on top (per směna and per shared setting)
function mergeAfterConflict(sum){
  var mine=JSON.parse(JSON.stringify(S)),base=JSON.parse(BASE||"{}");
  sb.rpc("get_state",{u:USEK}).then(function(r){
    if(r.error||!r.data||!r.data.data||!r.data.data.crewData||!base.crewData){setStatus("st_conf");toast(T("t_conflict"));loadState(true);return}
    var srv=r.data.data,out=JSON.parse(JSON.stringify(srv));
    Object.keys(mine).forEach(function(k){if(k!=="crewData"&&JSON.stringify(mine[k])!==JSON.stringify(base[k]))out[k]=mine[k]});
    CREW_IDS.forEach(function(c){if(JSON.stringify(mine.crewData[c])!==JSON.stringify(base.crewData[c]))out.crewData[c]=mine.crewData[c]});
    S=prepState(out);VER=r.data.version;BASE=JSON.stringify(prepState(srv));dirty=true;pendingSum.unshift(sum);render();save();
  },function(){dirty=true;pendingSum.unshift(sum);setStatus("st_offline");clearTimeout(saveTimer);saveTimer=setTimeout(save,5000)});
}
function loadState(force){
  if(!sb||!USEK)return Promise.resolve();
  if(!force&&(dirty||saving))return Promise.resolve();
  var u0=USEK;
  return sb.rpc("get_state",{u:u0}).then(function(r){
    if(USEK!==u0)return;
    if(r.error){if(!S){boot="error";bootErr=r.error.message;render()}return}
    S=prepState(r.data.data);BASE=JSON.stringify(S);VER=r.data.version;
    if(r.data.crews){CREWROLES=r.data.crews;var mc=myCrews();if(!CREW_SET||mc.indexOf(CREW)<0){var pref=null;try{pref=localStorage.getItem("hala_crew_"+USEK)}catch(e){}
      CREW=[pref,crewNow(S.schedule)].filter(function(x){return x&&mc.indexOf(x)>=0})[0]||mc[0]||"A";CREW_SET=true;cur=null;try{cur=localStorage.getItem(LS_DAY+USEK+CREW)}catch(e){}}
      ROLE=CREWROLES[CREW]||r.data.role;}else if(r.data.role)ROLE=r.data.role;if(r.data.name)USEKNAME=r.data.name;dirty=false;pendingSum=[];cacheState();
    if(boot!=="ready"){boot="ready"}
    setStatus("st_saved");render();
  });
}
function setStatus(k){statusKey=k;var el=$("#status");if(el)el.textContent=k?T(k):""}
window.addEventListener("beforeunload",function(){if(dirty){clearTimeout(saveTimer);save()}});
window.addEventListener("online",function(){if(dirty)save();else loadState()});
document.addEventListener("visibilitychange",function(){if(document.visibilityState==="visible"&&boot==="ready"){loadState();loadMsgs()}});

/* ---------- views ---------- */
function currentDay(){if(!S)return null;var ds=sortedDays();if(!ds.length)return null;var d=cur&&dayBy(cur);return d||ds[ds.length-1]}
function absWhy(d,id){return (d.why&&d.why[id])||"abs"}
function statusOf(d,p){
  var lo=loopOf(d,p.id);
  if((d.absent||[]).indexOf(p.id)>=0)return "__abs_"+absWhy(d,p.id);
  if(d.partak===p.id)return "__partak";
  if(inReserve(d,p.id))return "__res";
  if(d.train&&d.train[p.id])return "__train";
  return lo?lo.lid:"";
}
function viewRoll(d){
  var act=S.people.filter(function(p){return p.active});
  var atWork=act.filter(function(p){return present(d,p.id)}).length;
  var inRot=0;S.loops.forEach(function(l){inRot+=loopModel(d,l).eff.length});
  var h='<div class="card"><h2>'+T("roll_title")+'</h2><p class="mute" style="margin:0 0 6px">'+T("roll_hint")+'</p><div class="sumline">'+T("summary",{a:atWork,b:inRot})+'</div>';
  var groupsAbs={dov:[],nem:[],nv:[],abs:[]};
  (d.absent||[]).forEach(function(id){var p=person(id);if(p&&p.active)groupsAbs[absWhy(d,id)].push(p.name)});
  var chips=[];["dov","nem","nv","abs"].forEach(function(k){if(groupsAbs[k].length)chips.push('<span class="chip abs-'+k+'">'+T("abs_s_"+k)+': '+esc(groupsAbs[k].join(", "))+'</span>')});
  if(chips.length)h+='<div class="chips" style="margin:6px 0">'+chips.join("")+'</div>';
  h+='<div class="addp"><input type="text" id="newPerson" placeholder="'+T("np_ph")+'" style="flex:1;min-width:120px"><label class="mute"><input type="checkbox" id="newTrainee" checked> 🎓 '+T("trainee")+'</label><button class="pri sm" data-act="addPersonDay">＋ '+T("add")+'</button></div>';
  act.forEach(function(p){
    var val=statusOf(d,p),lo=loopOf(d,p.id),ab=val.indexOf("__abs")===0;
    var warn=lo&&val===lo.lid?missing(p,loop(lo.lid)||{positions:[]}):[];
    var lv=d.leave&&d.leave[p.id];
    var cls=ab?" rabs":val==="__res"||val==="__partak"?" rres":val==="__train"?" rtrn":"";
    var mt=d.train&&d.train[p.id]&&person(d.train[p.id]);
    h+='<div class="mrow'+cls+'"><span class="sp'+(ab?" strike":"")+'">'+esc(p.name)+(p.partak?' <span class="mute">★</span>':'')+(isOut(p.id)?' <span class="mute" title="výpomoc">↗</span>':'')+
      (p.trainee&&!ab?' <span class="trntag" data-trainopen="'+p.id+'">🎓 '+(mt?T("with_x",{x:esc(mt.name)}):T("no_mentor"))+'</span>':'')+
      (lv&&!ab?' <span class="warn">'+T("left_from",{n:lv})+'</span> <button class="sm" data-unleave="'+p.id+'">✕</button>':'')+
      (d.away&&d.away[p.id]&&!ab?' <span class="warn awaytag" data-awayopen="'+p.id+'|'+d.away[p.id].from+'">'+(d.away[p.id].why==="res"?"⌫ "+T("res_tag",{h:d.away[p.id].from}):(d.away[p.id].why==="vyp"?"↗ "+esc(d.away[p.id].pos||T("why_vyp")):"⏸")+' '+T("away_short",{a:d.away[p.id].from,b:d.away[p.id].to}))+'</span>':'')+
      (warn.length?' <span class="warn">'+T("cant",{x:warn.map(skillName).join(", ")})+'</span>':'')+'</span><select data-member="'+p.id+'">'+
      '<optgroup label="✓">'+S.loops.map(function(l){return '<option value="'+l.id+'" '+(val===l.id?"selected":"")+'>'+esc(gname(l))+'</option>'}).join("")+
      '<option value="__res" '+(val==="__res"?"selected":"")+'>'+T("reserve")+'</option>'+
      '<option value="__train" '+(val==="__train"?"selected":"")+'>🎓 '+T("train_opt")+'</option>'+
      (p.partak?'<option value="__partak" '+(val==="__partak"?"selected":"")+'>'+T("partak_today")+'</option>':'')+'</optgroup><optgroup label="✕">'+
      ["dov","nem","nv","abs"].map(function(k){return '<option value="__abs_'+k+'" '+(val==="__abs_"+k?"selected":"")+'>'+T("abs_"+k)+'</option>'}).join("")+'</optgroup><optgroup label="⏸">'+'<option value="__away">'+T("away_opt")+'</option><option value="__vyp">↗ '+T("vyp_opt")+'</option>'+'</optgroup><optgroup label="🏠">'+
      (function(){var o="";for(var x=2;x<=d.hours;x++)o+='<option value="__leave'+x+'">'+T("left_from",{n:x})+'</option>';return o})()+'</optgroup>'+
      (val===""?'<option value="" selected>—</option>':'')+'</select></div>';
  });
  return h+'</div>';
}
function viewDay(){
  var d=currentDay(),RO=!canEdit();
  if(!d&&RO)return '<div class="card empty-state mute">'+T("no_shifts")+'</div>';
  if(!d&&!S.positions.length){
    return '<div class="card"><div class="daytitle">'+T("setup_title")+'</div><ol class="steps"><li><a href="#positions">'+T("setup_1")+'</a></li><li><a href="#people">'+T("setup_2")+'</a></li><li>'+T("setup_3")+'</li></ol></div>'+
      '<div class="card row"><input type="date" id="firstDate" value="'+iso(new Date())+'"><button data-act="first">'+T("create_shift")+'</button></div>';
  }
  if(!d){
    return '<div class="card empty-state"><div class="daytitle">'+T("empty_title")+'</div><p class="mute">'+T("empty_text")+'</p>'+
      '<div class="row" style="justify-content:center"><input type="date" id="firstDate" value="'+iso(new Date())+'"><button class="pri" data-act="first">'+T("create_shift")+'</button></div></div>';
  }
  var ds=sortedDays(),idx=ds.indexOf(d);
  var h=viewHandIn(d)+'<div class="card"><div class="row"><button data-act="prev" '+(idx<=0?"disabled":"")+'>◀</button><button class="sp calbtn" data-act="cal"><div class="daytitle">📅 '+fmt(d.date)+'</div><div class="mute">'+(function(){var sl=dSlot(CREW,d),inf=slotInfo(sl),wd0=parse(d.date).getDay();return SLOT_ICON[sl]+' '+T("slot_"+sl)+(inf?' '+inf.start+'–'+inf.end:'')+(wd0===0||wd0===6?' · '+T("extra_shift"):'')})()+'</div><div class="mute">'+T("shift_of",{a:idx+1,b:ds.length,h:d.hours})+'</div></button><button data-act="next" '+(idx>=ds.length-1?"disabled":"")+'>▶</button></div>'+
    (RO?'':'<div class="row" style="margin-top:10px"><button class="acc sp" data-act="newday">'+T("next_day")+'</button></div>')+'</div>';
  var pk=S.people.filter(function(p){return p.active&&p.partak&&present(d,p.id)});
  if(RO){if(d.partak&&person(d.partak))h+='<div class="card row"><h2 style="margin:0" class="sp">'+T("partak_today")+'</h2><b>'+esc(person(d.partak).name)+'</b></div>'}
  else if(pk.length){
    h+='<div class="card"><div class="row"><h2 style="margin:0" class="sp">'+T("partak_today")+'</h2>'+pk.map(function(p){return '<span class="chip '+(d.partak===p.id?"on":"")+'" data-setpartak="'+p.id+'">'+esc(p.name)+'</span>'}).join("")+
      '<span class="chip '+(d.partak===null?"on":"")+'" data-setpartak="__none">'+T("nobody")+'</span></div></div>';
  }
  // ① roll call first
  h+=RO?myCard(d):viewRoll(d);
  // ② one table for all groups, like the notebook: rows = hours, columns = processes
  var G=S.loops.map(function(l){return {l:l,m:loopModel(d,l),all:l.positions.map(pos).filter(Boolean)}}).filter(function(g){return g.all.length});
  var anyExtra=(d.extras||[]).length>0;
  if(!RO){
  // helper
  var allPos=[];G.forEach(function(g){allPos=allPos.concat(g.m.ps)});
  var hrsOpt=function(from,sel){var o="";for(var i=from;i<=d.hours;i++)o+='<option value="'+i+'" '+(i===sel?"selected":"")+'>'+i+'</option>';return o};
  var X=exDraft,hl=helperByName(X.name),knows=function(p){return !hl||hl.pos.indexOf(p.id)>=0};
  var posOpts=function(sel,blank){var ok=allPos.filter(knows),no=allPos.filter(function(p){return !knows(p)});
    return (blank?'<option value="">'+T("ex_no2")+'</option>':'')+ok.map(function(p){return '<option value="'+p.id+'" '+(p.id===sel?"selected":"")+'>'+(hl?"✓ ":"")+esc(p.name)+'</option>'}).join("")+
      (no.length?'<optgroup label="'+T("ex_unknown")+'">'+no.map(function(p){return '<option value="'+p.id+'" '+(p.id===sel?"selected":"")+'>'+esc(p.name)+'</option>'}).join("")+'</optgroup>':'')};
  if(!X.pos1||allPos.every(function(p){return p.id!==X.pos1})){var f1=allPos.filter(knows)[0]||allPos[0];X.pos1=f1?f1.id:""}
  h+='<div class="card"><h2>'+T("helper_title")+'</h2>';
  (d.extras||[]).forEach(function(x){var p=pos(x.pos),hk=helperByName(x.name),warn=hk&&hk.pos.indexOf(x.pos)<0;h+='<div class="mrow"><span class="sp"><b>'+esc(x.name)+'</b>'+(hk&&hk.team?' <span class="mute">('+esc(hk.team)+')</span>':'')+' · '+esc(p?p.name:"?")+' · '+rangeTxt(x)+(warn?' <span class="warn">⚠ '+T("cant_w")+'</span>':'')+'</span><button class="sm danger" data-delextra="'+x.id+'">✕</button></div>'});
  h+='<datalist id="helperList">'+(S.helpers||[]).map(function(x){return '<option value="'+esc(x.name)+'">'+esc(x.team||"")+'</option>'}).join("")+'</datalist>';
  h+='<div class="row" style="margin-top:8px"><input type="text" id="exName" list="helperList" value="'+esc(X.name)+'" placeholder="'+T("ex_name_ph")+'" style="flex:1;min-width:150px"></div>';
  if(hl)h+='<div class="mute" style="margin:4px 2px">'+T("ex_knows",{x:hl.pos.map(function(id){var p=pos(id);return p?p.name:""}).filter(Boolean).join(", ")||"—"})+'</div>';
  h+='<div class="exseg"><b>1.</b><select id="exPos" data-exf="pos1">'+posOpts(X.pos1)+'</select><span class="mute">'+T("from")+'</span><select id="exFrom" data-exf="from" style="width:62px">'+hrsOpt(1,X.from)+'</select><span class="mute">'+T("hour_count")+'</span><select id="exHours" data-exf="h1" style="width:62px">'+hrsOpt(1,X.h1)+'</select></div>';
  var end1=Math.min(d.hours,X.from+X.h1-1);
  if(end1<d.hours)h+='<div class="exseg"><b>2.</b><select id="exPos2" data-exf="pos2">'+posOpts(X.pos2,true)+'</select>'+(X.pos2?'<span class="mute">'+T("ex_from_then",{h:end1+1})+'</span><select id="exHours2" data-exf="h2" style="width:62px">'+hrsOpt(1,Math.min(X.h2,d.hours-end1))+'</select>':'')+'</div>';
  h+='<div class="row" style="margin-top:8px"><span class="sp"></span><button class="pri" data-act="addExtra">'+T("add")+'</button></div>'+
    '<p class="mute" style="margin:6px 0 0">'+T("helper_hint")+'</p></div>';
  }
  h+='<h2 class="sect">'+T("rot_title")+'</h2>';
  if(!RO)h+='<div class="card row" style="padding:8px 12px"><span class="sp mute">'+T("autofill_q")+'</span><button class="sm'+(S.autoFill!==false?" pri":"")+'" data-act="autofill">'+(S.autoFill!==false?T("yes"):T("no"))+'</button></div>';
  h+='<div class="card" style="padding:8px"><div class="gridwrap"><table class="grid"><tr><th rowspan="2" class="hr sticky">'+T("hour_h")+'</th>';
  G.forEach(function(g){var short=g.m.ps.length-g.m.eff.length;
    h+='<th colspan="'+g.all.length+'" class="gh" style="background:'+g.l.color+'">'+esc(gname(g.l))+(short>0?' <span class="short">'+T("short",{n:short})+'</span>':'')+'</th>'});
  if(anyExtra)h+='<th rowspan="2" class="res">'+T("free_col")+'</th>';
  h+='</tr><tr>';
  G.forEach(function(g){g.all.forEach(function(p,i){var on=posActive(p,d);
    h+='<th class="colh'+(i===0?" gl":"")+(on?"":" offcol")+'" data-togglecol="'+p.id+'"><div class="pc">'+esc(p.code)+'</div>'+esc(p.name)+(on?'':'<div class="pc">'+T("off")+'</div>')+'</th>'})});
  h+='</tr>';
  for(var hr=0;hr<d.hours;hr++){
    h+='<tr class="'+(hr===curHourIdx(d)?"nowrow":"")+'"><td class="hr sticky">'+hourLabel(hr)+'</td>';
    var dh=dayHour(d,hr),displaced=dh.free.map(function(id){return person(id).name}),TRN=traineesAt(d,hr);
    G.forEach(function(g){
      g.all.forEach(function(ps,i){
        var gl=i===0?" gl":"";
        if(!posActive(ps,d)){h+='<td class="offcol'+gl+'"></td>';return}
        var s=g.m.ps.indexOf(ps),pr=person(dh.by[ps.id]),ex=extraAt(d,ps.id,hr);
        var nt=noteHtml(d,ps.id,hr)+(pr?trnHtml(TRN[pr.id]):'');
        if(ex){h+='<td class="cell extra'+gl+'" data-cell="'+g.l.id+'|'+hr+'|'+s+'">'+esc(ex.name)+nt+'</td>';return}
        var bad=pr&&!can(pr,ps);
        h+='<td class="cell'+gl+(bad?" bad":"")+(!pr?" none":"")+(dh.fixed[ps.id]?" fixed":dh.cross[ps.id]?" cross":"")+(PROFILE&&PROFILE.person_id&&pr&&pr.id===PROFILE.person_id?" me":"")+'" data-cell="'+g.l.id+'|'+hr+'|'+s+'">'+(pr?esc(pr.name):"—")+nt+'</td>';
      });
    });
    if(anyExtra)h+='<td class="res">'+esc(displaced.join(", "))+'</td>';
    h+='</tr>';
  }
  h+='</table></div>'+(RO?'':'<p class="mute" style="margin:6px 4px 0">'+T("grid_hint")+'</p>')+'</div>';
  if(!RO)h+=viewPauses(d);
  // reserve
  var auto=autoReserve(d),man=(d.reserve||[]).filter(function(id){return present(d,id)&&id!==d.partak});
  h+='<div class="card"><h2>'+T("reserve_title")+'</h2><div class="chips">';
  if(d.partak&&person(d.partak))h+='<span class="chip partak">★ '+esc(person(d.partak).name)+' · '+T("partak")+'</span>';
  man.forEach(function(id){h+=RO?'<span class="chip free">'+esc(person(id).name)+'</span>':'<span class="chip free" data-unreserve="'+id+'">'+esc(person(id).name)+' ✕</span>'});
  auto.forEach(function(id){h+='<span class="chip free">'+esc(person(id).name)+' · '+(isPartak(id)?T("partak"):T("extra_p"))+'</span>'});
  if(!(d.partak&&person(d.partak))&&!man.length&&!auto.length)h+='<span class="mute">—</span>';
  h+='</div>'+(RO?'':'<p class="mute" style="margin:8px 0 0">'+T("reserve_hint")+'</p>')+'</div>';
  if(RO)return h+'<div class="card row"><button data-act="copy" class="sp">'+T("copy")+'</button></div>';
  h+='<div class="card row" style="gap:6px"><span class="mute sp">'+T("hours_in_shift")+'</span><button class="sm" data-act="hminus">−</button><b>'+d.hours+'</b><button class="sm" data-act="hplus">＋</button></div>';
  h+=viewHandOut(d);
  h+='<div class="card row"><button data-act="redistribute" class="sp">'+T("redistribute")+'</button><button data-act="copy" class="sp">'+T("copy")+'</button><button data-act="del" class="danger">'+T("del_shift")+'</button></div>';
  return h;
}
function viewSheet(){
  if(!sheet)return "";
  if(sheet.type==="cal")return viewCal();
  if(sheet.type==="zavop"){var dz=currentDay(),pz1=pos(sheet.pid);if(!dz||!pz1)return "";var zp1=sheet.h>0?zavOf(dz,pz1.id,sheet.h-1):"";
    return '<div class="sheetbg" data-act="closesheet"></div><div class="sheet"><div class="row"><b class="sp" style="font-size:17px">🚗 '+esc(pz1.name)+' · '+T("hour",{n:sheet.h+1})+'</b><button class="sm" data-act="closesheet">✕</button></div>'+
      '<div class="noterow" style="margin-top:12px"><input type="text" inputmode="numeric" id="zavIn" value="'+esc(zavOf(dz,pz1.id,sheet.h))+'" placeholder="'+T("zav_ph")+(zp1?' · '+T("zav_prev")+' '+esc(zp1):'')+'" style="flex:1"><button class="pri" data-act="zavop">'+T("save")+'</button></div><div class="mute">'+everyTxt(pz1)+'</div></div>'}
  if(sheet.type==="lang"){
    return '<div class="sheetbg"'+(sheet.first?'':' data-act="closesheet"')+'></div><div class="sheet"><b style="font-size:17px">🌐 Jazyk · Мова · Язык · Language</b><div class="plist" style="margin-top:10px">'+
      Object.keys(LANGS).map(function(k){return '<button class="pick'+(k===LANG?" acc":"")+'" data-lang="'+k+'"><b>'+LANGS[k]+'</b><span class="mute">'+k.toUpperCase()+'</span></button>'}).join("")+'</div></div>';
  }
  var d=currentDay();if(!d)return "";
  if(sheet.type==="train"){
    var tp=person(sheet.id),cur0=d.train&&d.train[sheet.id];
    var cands=[];S.loops.forEach(function(l){loopModel(d,l).eff.forEach(function(id){cands.push({id:id,g:gname(l)})})});
    return '<div class="sheetbg" data-act="closesheet"></div><div class="sheet"><div class="row"><b class="sp">🎓 '+esc(tp.name)+' — '+T("trainee")+'</b><button class="sm" data-act="closesheet">✕</button></div><p class="mute" style="margin:6px 0 10px">'+T("mentor_q")+'</p><div class="plist">'+
      cands.map(function(c){return '<button class="pick'+(c.id===cur0?" acc":"")+'" data-mentor="'+sheet.id+'|'+c.id+'"><b>'+esc(person(c.id).name)+'</b><span class="mute">'+esc(c.g)+'</span></button>'}).join("")+'</div>'+
      '<div class="plist" style="grid-template-columns:1fr;margin-top:10px">'+(tp.trainee?'<button class="pick" data-traindone="'+sheet.id+'"><b>✓ '+T("train_done")+'</b><span class="mute">'+T("train_done_d")+'</span></button>':'')+
      (cur0?'<button class="pick no" data-mentor="'+sheet.id+'|"><b>'+T("train_stop")+'</b></button>':'')+'</div></div>';
  }
  if(sheet.type==="away"){
    var ap=person(sheet.id),af=sheet.from,at=sheet.to;
    var chips=function(kind,lo,hi,sel){var o="";for(var x=lo;x<=hi;x++)o+='<button class="sm'+(x===sel?" pri":"")+'" data-awayset="'+kind+'|'+x+'">'+x+'</button>';return o};
    return '<div class="sheetbg" data-act="closesheet"></div><div class="sheet"><div class="row"><b class="sp">'+(sheet.why==="vyp"?"↗ ":"⏸ ")+esc(ap.name)+' — '+T(sheet.why==="vyp"?"why_vyp":"away_title")+'</b><button class="sm" data-act="closesheet">✕</button></div>'+
      '<div class="seg" style="margin-top:8px"><button class="'+(sheet.why!=="vyp"?"on":"")+'" data-awaywhy="par">⏸ '+T("why_par")+'</button><button class="'+(sheet.why==="vyp"?"on":"")+'" data-awaywhy="vyp">↗ '+T("why_vyp")+'</button></div>'+
      (sheet.why==="vyp"?'<p class="mute" style="margin:10px 0 4px">'+T("ext_pos_q")+'</p><div class="chips">'+(S.extPos||[]).map(function(x){return '<span class="chip'+(sheet.pos===x?" on":"")+'" data-extsel="'+esc(x)+'">'+esc(x)+'</span>'}).join("")+'</div>'+
        '<div class="row" style="margin-top:6px"><input type="text" id="extNew" placeholder="'+T("ext_new_ph")+'" style="flex:1"><button class="sm" data-act="extAddSel">'+T("add")+'</button></div>':'')+
      '<p class="mute" style="margin:8px 0 4px">'+T("away_from")+'</p><div class="row" style="gap:4px">'+chips("f",1,d.hours,af)+'</div>'+
      '<p class="mute" style="margin:10px 0 4px">'+T("away_back")+'</p><div class="row" style="gap:4px">'+chips("b",af+1,d.hours,at+1)+'<button class="sm'+(at>=d.hours?" pri":"")+'" data-awayset="b|'+(d.hours+1)+'">'+T("till_end")+'</button></div>'+
      (sheet.why==="vyp"&&sheet.pos?'<p style="margin:10px 0 0">↗ <b>'+esc(sheet.pos)+'</b></p>':'')+
      '<p style="margin:12px 0">'+(at>=d.hours?T("away_sum_all",{name:'<b>'+esc(ap.name)+'</b>',a:af}):T("away_sum",{name:'<b>'+esc(ap.name)+'</b>',a:af,b:at,c:at+1}))+'</p>'+
      '<div class="plist" style="grid-template-columns:1fr"><button class="pick acc" data-awaysave="1"><b>✓ '+T("save")+'</b></button>'+
      (d.away&&d.away[ap.id]?'<button class="pick no" data-awaydel="'+ap.id+'"><b>'+T("away_del")+'</b></button>':'')+'</div></div>';
  }
  if(sheet.type==="partak"){
    var pk=S.people.filter(function(p){return p.active&&p.partak&&present(d,p.id)});
    return '<div class="sheetbg"></div><div class="sheet"><div class="row"><b class="sp" style="font-size:17px">'+T("partak_q")+'</b><button class="langbtn dark" data-act="lang">🌐 '+LANG.toUpperCase()+'</button></div><p class="mute" style="margin:4px 0 10px">'+fmt(d.date)+'. '+T("partak_q_hint")+'</p><div class="plist">'+
      pk.map(function(p){return '<button class="pick" data-setpartak="'+p.id+'"><b>'+esc(p.name)+'</b></button>'}).join("")+
      '<button class="pick no" data-setpartak="__none"><b>'+T("nobody")+'</b><span class="mute">'+T("no_partak")+'</span></button></div></div>';
  }
  var l=loop(sheet.lid),m=loopModel(d,l),ps=m.ps[sheet.s],dhs=dayHour(d,sheet.h),curP=person(dhs.by[ps.id]);
  var title=ps.name+" · "+T("hour",{n:sheet.h+1});
  var head='<div class="sheetbg" data-act="closesheet"></div><div class="sheet"><div class="row"><b class="sp">'+esc(title)+'</b><button class="sm" data-act="closesheet">✕</button></div>';
  var nk=ps.id+'|'+sheet.h;
  head+='<div class="noterow"><span>📝</span><input type="text" id="noteIn" value="'+esc(noteOf(d,ps.id,sheet.h))+'" placeholder="'+T("note_ph")+'" style="flex:1"><button class="sm pri" data-notesave="'+nk+'">'+T("save")+'</button>'+(noteOf(d,ps.id,sheet.h)?'<button class="sm danger" data-noteclear="'+nk+'">✕</button>':'')+'</div>';
  if(ps.zav){var zk=ps.id+'|'+sheet.h,zprev=sheet.h>0?zavOf(d,ps.id,sheet.h-1):(function(){var pv=prevShift(d),lz=pv&&lastZav(pv.d,ps.id);return lz?lz.v:""})();
    head+='<div class="noterow"><span>🚗</span><input type="text" inputmode="numeric" id="zavIn" value="'+esc(zavOf(d,ps.id,sheet.h))+'" placeholder="'+T("zav_ph")+(zprev?' · '+T("zav_prev")+' '+esc(zprev):'')+'" style="flex:1"><button class="sm pri" data-zavsave="'+zk+'">'+T("save")+'</button></div><div class="mute" style="margin:-4px 0 8px 28px">'+everyTxt(ps)+'</div>';}
  var exc=extraAt(d,ps.id,sheet.h);
  if(exc)return head+'<p>'+T("helper_here",{name:'<b>'+esc(exc.name)+'</b>',range:rangeTxt(exc)})+(curP?' '+T("by_rot",{name:esc(curP.name)}):'')+'</p><button class="pick no" data-delextra="'+exc.id+'"><b>'+T("remove_x",{name:esc(exc.name)})+'</b></button></div>';
  if(sheet.confirm){
    var cp=person(sheet.confirm);
    return head+'<p style="margin:8px 0 12px">'+T("confirm_q",{a:'<b>'+esc(cp.name)+'</b>',p:'<b>'+esc(ps.name)+'</b>',h:sheet.h+1})+(curP?'<br><span class="mute">'+T("now_here",{name:esc(curP.name)})+'</span>':'')+(can(cp,ps)?'':'<br><span class="warn">'+T("cant_pos",{name:esc(cp.name)})+'</span>')+'</p>'+
      '<div class="plist" style="grid-template-columns:1fr"><button class="pick" data-confirm="hour"><b>'+T("c_hour")+'</b><span class="mute">'+T("c_hour_d")+'</span></button>'+
      '<button class="pick" data-confirm="swap"><b>'+T("c_swap")+'</b><span class="mute">'+T("c_swap_d")+'</span></button>'+
      '<button class="pick no" data-act="cancelconfirm"><b>'+T("cancel")+'</b></button></div></div>';
  }
  var h=head,fx=fixAt(d,ps.id,sheet.h);
  if(fx&&dhs.fixed[ps.id])h+='<div class="row" style="margin:8px 0"><span class="sp">'+T("fixed_by_hand",{name:'<b>'+esc(fx.id?(person(fx.id)?person(fx.id).name:"?"):"—")+'</b>'})+'</span><button class="sm danger" data-unfix="'+ps.id+'|'+sheet.h+'">'+T("remove")+'</button></div>';
  if(sheet.h>0){var prevId=dayHour(d,sheet.h-1).by[ps.id],prevP=person(prevId);
    if(prevP&&prevId!==dhs.by[ps.id])h+='<button class="pick acc" style="width:100%;margin:6px 0" data-pick="'+prevId+'"><b>'+T("keep_more",{name:esc(prevP.name)})+'</b><span>'+T("was_here",{h:sheet.h})+'</span></button>';}
  h+='<p class="mute" style="margin:4px 0 8px">'+T("now_pick",{name:'<b>'+(curP?esc(curP.name):T("nobody_here"))+'</b>'})+'</p><div class="plist">';
  var list=S.people.filter(function(p){return p.active&&present(d,p.id)&&!goneHard(d,p.id,sheet.h)&&p.id!==dhs.by[ps.id]&&p.id!==d.partak});
  list.sort(function(a,b){return (can(b,ps)?1:0)-(can(a,ps)?1:0)});
  list.forEach(function(p){
    var lo=loopOf(d,p.id),lname=lo?gname(loop(lo.lid)):"";
    var where=T("reserve_w");if(lo&&!inReserve(d,p.id)){for(var k in dhs.by)if(dhs.by[k]===p.id)where=pos(k).name;if(where===T("reserve_w")&&dhs.free.indexOf(p.id)>=0)where=T("free_w")}
    h+='<button class="pick'+(!can(p,ps)?" no":"")+'" data-pick="'+p.id+'"><b>'+esc(p.name)+'</b><span class="mute">'+esc(lname)+" · "+esc(where)+(!can(p,ps)?" · "+T("cant_w"):"")+'</span></button>';
  });
  if(curP)h+='<button class="pick no" data-clearcell="'+ps.id+'|'+sheet.h+'"><b>⌫ '+T("clear_cell",{h:sheet.h+1})+'</b><span class="mute">'+T("clear_cell_d",{name:esc(curP.name)})+'</span></button>';
  if(curP)h+='<button class="pick no" data-resfrom="'+curP.id+'|'+(sheet.h+1)+'"><b>⌫ '+T("res_from",{name:esc(curP.name),h:sheet.h+1})+'</b><span class="mute">'+T("res_from_d")+'</span></button>';
  if(curP)h+='<button class="pick no" data-leave="'+curP.id+'"><b>'+T("leave_btn",{name:esc(curP.name),h:sheet.h+1})+'</b><span class="mute">'+(sheet.h===0?T("leave_all"):T("leave_part",{h:sheet.h}))+'</span></button>';
  if(curP)h+='<button class="pick no" data-awayopen="'+curP.id+'|'+(sheet.h+1)+'|vyp"><b>↗ '+T("vyp_btn",{name:esc(curP.name)})+'</b><span class="mute">'+T("away_btn_d",{h:sheet.h+1})+(isOut(curP.id)?' · ✓':'')+'</span></button>';
  if(curP)h+='<button class="pick no" data-awayopen="'+curP.id+'|'+(sheet.h+1)+'"><b>'+T("away_btn",{name:esc(curP.name)})+'</b><span class="mute">'+T("away_btn_d",{h:sheet.h+1})+'</span></button>';
  if(curP)h+='<button class="pick no" data-pick="__res"><b>'+T("to_res",{name:esc(curP.name)})+'</b><span class="mute">'+T("to_res_d")+'</span></button>';
  return h+'</div></div>';
}
function viewHistory(){
  var ds=sortedDays().reverse();
  if(!ds.length)return '<div class="card empty-state mute">'+T("no_shifts")+'</div>';
  var c=currentDay();
  var h='<div class="card"><p class="mute" style="margin:0 0 8px">'+T("hist_hint")+'</p>';
  ds.forEach(function(d){
    h+='<div class="hrow'+(c&&c.date===d.date?" cur":"")+'" data-open="'+d.date+'"><b>'+fmtShort(d.date)+'</b><div class="mute">';
    var dh=dayHour(d,0);
    h+=S.loops.map(function(l){var m=loopModel(d,l);var names=m.ps.map(function(p){var x=person(dh.by[p.id]);return x?x.name:"—"});return '<span style="color:'+l.color+'">●</span> '+esc(names.join(", "))}).join("<br>");
    if(d.partak&&person(d.partak))h+='<br>★ '+T("partak")+': '+esc(person(d.partak).name);
    if((d.absent||[]).length)h+='<br>✕ '+esc(d.absent.map(function(id){var p=person(id);return p?p.name+" ("+T("abs_s_"+absWhy(d,id))+")":""}).join(", "));
    h+='</div></div>';
  });
  return h+'</div>';
}
function viewPartaci(force){
  if(!canEdit()||!S)return "";var pk=S.people.filter(function(p){return p.partak&&p.active});
  if(!force&&(pk.length||ROLE!=="mistr"))return "";
  return '<div class="card"><h2>★ '+T("pk_title",{c:CREW})+'</h2>'+(pk.length?'<div class="row" style="flex-wrap:wrap;gap:6px">'+pk.map(function(p){return '<span class="chip partak">★ '+esc(p.name)+'</span>'}).join("")+'</div>':'<p class="mute" style="margin:0 0 6px">'+T("pk_empty")+'</p>')+
    '<div class="row" style="margin-top:8px"><input type="text" id="newPk" placeholder="'+T("pk_ph")+'" style="flex:1"><button class="pri" data-act="addPk">＋ '+T("add")+'</button></div><p class="mute" style="margin:8px 0 0">'+T("pk_hint")+'</p></div>';
}
function viewPeople(){
  var h=viewPartaci(true)+'<div class="card"><h2>'+T("add_person")+'</h2><div class="row"><input type="text" id="newName" placeholder="'+T("name")+'" style="flex:1"><button class="pri" data-act="addPerson">'+T("add")+'</button></div></div>';
  h+='<div class="card"><h2>'+T("people_title",{n:S.people.filter(function(p){return p.active}).length})+'</h2><p class="mute" style="margin:0 0 8px">'+T("skill_hint")+'</p>';
  S.people.forEach(function(p){
    h+='<div class="person'+(p.active?"":" inact")+'"><div class="row"><input type="text" value="'+esc(p.name)+'" data-rename="'+p.id+'" style="flex:1;max-width:200px;font-weight:600">'+
      '<span class="sp"></span><button class="sm'+(p.partak?" pri":"")+'" data-partakflag="'+p.id+'">'+T("partak_btn")+'</button><button class="sm" data-toggleperson="'+p.id+'">'+(p.active?T("in_team"):T("not_team"))+'</button><button class="sm danger" data-delperson="'+p.id+'">✕</button></div>'+
      '<div class="chips" style="margin-top:8px">'+S.skills.map(function(s){var on=p.skills.indexOf(s.id)>=0;return '<span class="chip '+(on?"on":"")+'" data-skill="'+p.id+'|'+s.id+'">'+esc(s.name)+'</span>'}).join("")+'</div></div>';
  });
  return h+'</div>';
}
function viewPositions(){
  var h=viewSchedule()+'<div class="card"><div class="row"><span class="mute sp">'+T("hours_new")+'</span><button class="sm" data-act="dhminus">−</button><b>'+(S.hours||7)+'</b><button class="sm" data-act="dhplus">＋</button></div></div>';
  var inLoop={};S.loops.forEach(function(l){l.positions.forEach(function(id){inLoop[id]=l.id})});
  S.loops.forEach(function(l){
    h+='<div class="card" style="border-top:4px solid '+l.color+'"><div class="row"><input type="text" value="'+esc(gname(l))+'" data-lname="'+l.id+'" style="flex:1;font-weight:700"><button class="sm danger" data-delloop="'+l.id+'">✕</button></div>'+
      '<p class="mute" style="margin:6px 0">'+T("order_hint")+'</p>';
    l.positions.forEach(function(pid,i){var p=pos(pid);if(!p)return;
      h+='<div class="person'+(p.active?"":" inact")+'"><div class="row"><b style="width:22px">'+(i+1)+'.</b><input type="text" value="'+esc(p.code)+'" data-pcode="'+p.id+'" style="width:72px"><input type="text" value="'+esc(p.name)+'" data-pname="'+p.id+'" style="flex:1;min-width:110px"></div>'+
        '<div class="row" style="margin-top:6px"><select data-pskill="'+p.id+'" style="max-width:130px">'+S.skills.map(function(s){return '<option value="'+s.id+'" '+(s.id===p.skill?"selected":"")+'>'+esc(s.name)+'</option>'}).join("")+'</select>'+
        '<button class="sm" data-togglepos="'+p.id+'">'+(p.active?T("pos_on"):T("pos_off"))+'</button><label class="sm" style="display:flex;align-items:center;gap:4px;white-space:nowrap"><input type="checkbox" data-pzav="'+p.id+'" '+(p.zav?"checked":"")+'>'+T("zav_pos")+'</label>'+
        (p.zav?'<select data-pevery="'+p.id+'" style="width:auto">'+[1,2,3,4,5,6,8,10].map(function(n){return '<option value="'+n+'" '+((p.every||1)===n?"selected":"")+'>'+(n>1?T("every_n",{n:n}):T("every_1"))+'</option>'}).join("")+'</select>':'')+'<span class="sp"></span><button class="sm" data-up="'+l.id+'|'+i+'" '+(i===0?"disabled":"")+'>▲</button><button class="sm" data-down="'+l.id+'|'+i+'" '+(i===l.positions.length-1?"disabled":"")+'>▼</button><button class="sm danger" data-delpos="'+p.id+'">✕</button></div></div>';
    });
    var free=S.positions.filter(function(p){return !inLoop[p.id]});
    h+='<div class="row" style="margin-top:10px">'+(free.length?'<select data-addexisting="'+l.id+'" style="max-width:190px"><option value="">'+T("insert_pos")+'</option>'+free.map(function(p){return '<option value="'+p.id+'">'+esc(p.code+" "+p.name)+'</option>'}).join("")+'</select>':'')+'<button class="sm pri" data-addpos="'+l.id+'">'+T("new_pos")+'</button></div></div>';
  });
  h+='<div class="card"><button data-act="addLoop">'+T("add_group")+'</button></div>';
  h+='<div class="card"><h2>'+T("imp_title")+'</h2><p class="mute" style="margin:0 0 8px">'+T("imp_hint")+'</p><textarea id="impData" rows="3" placeholder="{&quot;people&quot;:…}"></textarea><button class="pri" style="margin-top:8px" data-act="import">'+T("imp_btn")+'</button></div>';
  h+='<div class="card"><h2>'+T("skills")+'</h2><div class="chips">'+S.skills.map(function(s){return '<span class="chip">'+esc(s.name)+'</span>'}).join("")+'</div><div class="row" style="margin-top:8px"><input type="text" id="newSkill" placeholder="'+T("new_skill")+'" style="flex:1"><button data-act="addSkill">'+T("add")+'</button></div></div>';
  return h;
}


/* ---------- výpomoc directory ---------- */
var exDraft={name:"",pos1:"",from:1,h1:4,pos2:"",h2:3};
function helperByName(n){if(!n)return null;n=n.toLowerCase();var a=S.helpers||[];for(var i=0;i<a.length;i++)if(a[i].name.toLowerCase()===n)return a[i];return null}
function defExt(pid){var o=(S.outgoing||[]).filter(function(x){return x.pid===pid})[0];if(o&&o.note&&(S.extPos||[]).indexOf(o.note)>=0)return o.note;return (S.extPos||[])[0]||''}
function isOut(pid){return (S.outgoing||[]).some(function(o){return o.pid===pid})}
function viewHelp(){
  S.helpers=S.helpers||[];S.outgoing=S.outgoing||[];
  var allPos=[];S.loops.forEach(function(l){allPos=allPos.concat(l.positions.map(pos).filter(Boolean))});
  var h='<div class="card"><h2>'+T("hp_in_title")+'</h2><p class="mute" style="margin:0 0 8px">'+T("hp_in_hint")+'</p>';
  S.helpers.forEach(function(x){
    h+='<div class="person"><div class="row"><input type="text" value="'+esc(x.name)+'" data-hname="'+x.id+'" style="flex:1;max-width:170px;font-weight:600"><input type="text" value="'+esc(x.team||"")+'" data-hteam="'+x.id+'" placeholder="'+T("hp_team")+'" style="flex:1;max-width:150px"><span class="sp"></span><button class="sm danger" data-delhelper="'+x.id+'">✕</button></div>'+
      '<div class="chips" style="margin-top:8px">'+allPos.map(function(p){return '<span class="chip '+(x.pos.indexOf(p.id)>=0?"on":"")+'" data-hpos="'+x.id+'|'+p.id+'">'+esc(p.name)+'</span>'}).join("")+'</div></div>';
  });
  h+='<div class="row" style="margin-top:10px"><input type="text" id="newHelper" placeholder="'+T("name")+'" style="flex:1"><input type="text" id="newHelperTeam" placeholder="'+T("hp_team")+'" style="flex:1"><button class="pri" data-act="addHelper">'+T("add")+'</button></div></div>';
  h+='<div class="card"><h2>'+T("ext_title")+'</h2><p class="mute" style="margin:0 0 8px">'+T("ext_hint")+'</p><div class="chips">'+(S.extPos||[]).map(function(x){return '<span class="chip on" data-extdel="'+esc(x)+'">'+esc(x)+' ✕</span>'}).join("")+'</div>'+
    '<div class="row" style="margin-top:8px"><input type="text" id="extNew2" placeholder="'+T("ext_new_ph")+'" style="flex:1"><button class="pri" data-act="extAdd">'+T("add")+'</button></div></div>';
  h+='<div class="card"><h2>'+T("hp_out_title")+'</h2><p class="mute" style="margin:0 0 8px">'+T("hp_out_hint")+'</p>';
  S.outgoing.forEach(function(o){var p=person(o.pid);
    h+='<div class="person"><div class="row"><b style="min-width:80px">'+esc(p?p.name:"?")+'</b><input type="text" value="'+esc(o.team||"")+'" data-oteam="'+o.id+'" placeholder="'+T("hp_team")+'" style="flex:1;max-width:140px"><input type="text" value="'+esc(o.note||"")+'" data-onote="'+o.id+'" placeholder="'+T("hp_note")+'" style="flex:2;min-width:140px"><button class="sm danger" data-delout="'+o.id+'">✕</button></div></div>';
  });
  var avail=S.people.filter(function(p){return p.active});
  h+='<div class="row" style="margin-top:10px"><select id="newOut" style="flex:1;max-width:none">'+avail.map(function(p){return '<option value="'+p.id+'">'+esc(p.name)+'</option>'}).join("")+'</select><button class="pri" data-act="addOut">'+T("add")+'</button></div></div>';
  return h;
}

/* ---------- short breaks ---------- */
var pzCand=null; // {id, lid} chosen at random, not yet on break
function pz(d){if(!d.pz)d.pz={len1:10,len2:7,half:1,on:{},done1:[],done2:[]};var z=d.pz;z.on=z.on||{};z.done1=z.done1||[];z.done2=z.done2||[];z.log=z.log||[];return z}
function hm(ts){var x=new Date(ts);return x.getHours()+':'+String(x.getMinutes()).padStart(2,'0')}
function pzLog(z,id,half){for(var i=z.log.length-1;i>=0;i--)if(z.log[i].id===id&&z.log[i].half===half)return z.log[i];return null}
function pzDiff(r){var df=(r.e-r.s)/1000-r.len*60;return df>0?'<span class="pzd late">'+T('pz_late',{t:mmss(df)})+'</span>':'<span class="pzd ok">'+T('pz_early',{t:mmss(-df)})+'</span>'}
function pzWorking(d,lid){var z=pz(d),h0=z.half===1?0:(S.slotMin===30?8:4);var r=[];S.loops.forEach(function(l){if(lid&&lid!=="any"&&l.id!==lid)return;loopModel(d,l).eff.forEach(function(id){if(!gone(d,id,Math.min(h0,d.hours-1)))r.push({id:id,lid:l.id})})});return r}
function pzEligible(d,lid){var z=pz(d),done=z.half===1?z.done1:z.done2;return pzWorking(d,lid).filter(function(x){return done.indexOf(x.id)<0&&!z.on[x.id]})}
function mmss(sec){sec=Math.max(0,Math.round(sec));return Math.floor(sec/60)+":"+String(sec%60).padStart(2,"0")}
function viewPauses(d){
  var z=pz(d),len=z.half===1?z.len1:z.len2;
  var h='<h2 class="sect">'+T("pz_title")+'</h2><div class="card">';
  h+='<div class="row"><span class="mute sp">'+T("pz_len1")+'</span>'+[10,15].map(function(v){return '<button class="sm'+(z.len1===v?" pri":"")+'" data-plen="1|'+v+'">'+v+' '+T("pz_min")+'</button>'}).join("")+'</div>';
  h+='<div class="row" style="margin-top:6px"><span class="mute sp">'+T("pz_len2")+'</span>'+[7,12].map(function(v){return '<button class="sm'+(z.len2===v?" pri":"")+'" data-plen="2|'+v+'">'+v+' '+T("pz_min")+'</button>'}).join("")+'</div>';
  h+='<div class="seg" style="margin-top:10px"><button class="'+(z.half===1?"on":"")+'" data-phalf="1">'+T("pz_half1")+' · '+z.len1+' '+T("pz_min")+'</button><button class="'+(z.half===2?"on":"")+'" data-phalf="2">'+T("pz_half2")+' · '+z.len2+' '+T("pz_min")+'</button></div>';
  // currently on break
  Object.keys(z.on).forEach(function(id){var o=z.on[id],p=person(id);if(!p)return;
    h+='<div class="pzon"><span class="sp"><b>☕ '+esc(p.name)+'</b> · '+T("pz_went",{t:hm(o.start)})+' · <span class="timer" data-timer="'+o.start+'|'+o.len+'"></span></span><button class="sm" data-pcancel="'+id+'">'+T("pz_cancel")+'</button><button class="pri" data-pback="'+id+'">'+T("pz_back")+'</button></div>'});
  // random pick
  if(pzCand&&person(pzCand.id)){
    h+='<div class="pzcand"><div style="font-size:18px;margin-bottom:8px">'+T("pz_chosen",{name:'<b>'+esc(person(pzCand.id).name)+'</b>'})+'</div><div class="row"><button class="acc sp" data-pstart="'+pzCand.id+'">'+T("pz_go",{m:len})+'</button><button data-prand="'+pzCand.lid+'">'+T("pz_other")+'</button></div></div>';
  }
  h+='<div class="row" style="margin-top:10px">'+S.loops.map(function(l){var n=pzEligible(d,l.id).length;return '<button class="sp" data-prand="'+l.id+'" style="border-color:'+l.color+'" '+(n?"":"disabled")+'>'+T("pz_rand",{g:esc(gname(l))})+' <span class="mute">('+n+')</span></button>'}).join("")+'</div>';
  var nl=pzEligible(d,"any").length;
  h+='<div class="row" style="margin-top:6px"><button class="sp" data-prand="any" '+(nl?"":"disabled")+'>'+T("pz_rand",{g:T("pz_any")})+'</button><span class="mute">'+(nl?T("pz_left",{n:nl}):T("pz_none_left"))+'</span></div>';
  // table of marks
  h+='<p class="mute" style="margin:12px 0 6px"><b>'+T("pz_table")+'</b></p>';
  S.loops.forEach(function(l){var ids=[];dayLoop(d,l.id).people.forEach(function(id){if(present(d,id)&&!inReserve(d,id)&&id!==d.partak)ids.push(id)});
    z.done1.concat(z.done2).forEach(function(id){if(ids.indexOf(id)<0&&loopOf(d,id)&&loopOf(d,id).lid===l.id)ids.push(id)});
    if(!ids.length)return;
    h+='<table class="pzt"><tr><th class="pzg" style="background:'+l.color+'">'+esc(gname(l))+'</th>'+ids.map(function(id){var p=person(id);return '<th data-pmanual="'+id+'">'+esc(p?p.name:"?")+(z.on[id]?' ☕':'')+'</th>'}).join("")+'</tr>'+
      '<tr><td class="pzl">+ '+z.len1+'′</td>'+ids.map(function(id){var r=pzLog(z,id,1);return z.done1.indexOf(id)>=0?'<td class="pzm" data-pundo="'+id+'|1">+'+(r?'<div class="pzt-t">'+hm(r.s)+'–'+hm(r.e)+'</div>':'')+'</td>':'<td></td>'}).join("")+'</tr>'+
      '<tr><td class="pzl">× '+z.len2+'′</td>'+ids.map(function(id){var r=pzLog(z,id,2);return z.done2.indexOf(id)>=0?'<td class="pzm x" data-pundo="'+id+'|2">×'+(r?'<div class="pzt-t">'+hm(r.s)+'–'+hm(r.e)+'</div>':'')+'</td>':'<td></td>'}).join("")+'</tr></table>';
  });
  if(z.log.length){
    h+='<p class="mute" style="margin:12px 0 4px"><b>'+T("pz_logt")+'</b></p>';
    z.log.slice().sort(function(a,b){return b.s-a.s}).forEach(function(r){var p=person(r.id);
      h+='<div class="pzlog"><span class="pzh">'+(r.half===1?"+":"×")+'</span><b>'+esc(p?p.name:"?")+'</b><span>'+hm(r.s)+' → '+hm(r.e)+'</span><span class="mute">('+mmss((r.e-r.s)/1000)+' / '+r.len+' '+T("pz_min")+')</span>'+pzDiff(r)+'</div>'});
  }
  h+='<p class="mute" style="margin:6px 0 0">'+T("pz_hint")+'</p></div>';
  return h;
}
function updTimers(){var els=document.querySelectorAll("[data-timer]");for(var i=0;i<els.length;i++){var a=els[i].getAttribute("data-timer").split("|"),rem=(+a[0]+(+a[1])*60000-Date.now())/1000;
  els[i].textContent=rem>=0?T("pz_left_t",{t:mmss(rem)}):T("pz_over_t",{t:mmss(-rem)});els[i].className="timer"+(rem<0?" over":"")}}
setInterval(updTimers,1000);

/* ---------- actions ---------- */
var pendingDel=null;
function confirm2(key,btn,txt){if(pendingDel===key)return true;pendingDel=key;btn.textContent=txt;setTimeout(function(){if(pendingDel===key){pendingDel=null;render()}},3000);return false}
function setAbsent(d,id,why){d.absent=d.absent||[];if(d.absent.indexOf(id)<0)d.absent.push(id);d.why=d.why||{};d.why[id]=why||"abs"}
function clearAbsent(d,id){d.absent=(d.absent||[]).filter(function(x){return x!==id});if(d.why)delete d.why[id]}
function pick(d,id){
  var l=loop(sheet.lid),m=loopModel(d,l),w=who(d,m,sheet.h,sheet.s),lp=dayLoop(d,l.id).people;
  if(id==="__res"){var cid=dayHour(d,sheet.h).by[m.ps[sheet.s].id];if(cid){d.reserve=d.reserve||[];d.reserve.push(cid)}sheet=null;change(T("t_res"));return}
  if(inReserve(d,id)){d.reserve=d.reserve.filter(function(x){return x!==id});if(w.id)d.reserve.push(w.id)}
  var target=w.id?lp.indexOf(w.id):-1;
  var src=loopOf(d,id);
  if(!src){ if(target<0)lp.push(id);else lp.splice(target,0,id);}
  else if(src.lid===l.id){
    if(target<0){lp.splice(src.j,1);lp.push(id)} else {lp[target]=id;lp[src.j]=w.id}
  }else{
    var other=dayLoop(d,src.lid).people;
    if(target<0){other.splice(src.j,1);lp.push(id)} else {lp[target]=id;other[src.j]=w.id}
  }
  sheet=null;change(T("t_swapped"));
}
document.addEventListener("click",function(e){
  var t=e.target.closest("[data-zavsave],[data-act],[data-cell],[data-pick],[data-skill],[data-toggleperson],[data-delperson],[data-togglepos],[data-delpos],[data-up],[data-down],[data-open],[data-addpos],[data-delloop],[data-setpartak],[data-unreserve],[data-partakflag],[data-delextra],[data-togglecol],[data-confirm],[data-unfix],[data-leave],[data-unleave],[data-lang],[data-plen],[data-phalf],[data-prand],[data-pstart],[data-pback],[data-pcancel],[data-pundo],[data-pmanual],[data-awayopen],[data-awayset],[data-awaysave],[data-awaydel],[data-hpos],[data-delhelper],[data-delout],[data-awaywhy],[data-notesave],[data-noteclear],[data-extsel],[data-extdel],[data-clearcell],[data-resfrom],[data-resolve],[data-ureset],[data-udel],[data-mentor],[data-traindone],[data-trainopen],[data-ctdel]");
  if(!t)return;
  var d=currentDay(),act=t.getAttribute("data-act");
  var ROOK={install:1,lang:1,prev:1,next:1,closesheet:1,copy:1,logout:1,login:1,retry:1,push:1,sendmsg:1,copycode:1,closecode:1,jreload:1};
  if(act==="login"){doLogin();return}
  if(act==="install"){if(installEvt){installEvt.prompt();installEvt.userChoice.then(function(){installEvt=null;render()})}return}
  if(act==="logout"){doLogout();return}
  if(act==="retry"){afterLogin();return}
  if(act==="push"){enablePush();return}
  if(act==="sendmsg"){sendMsg();return}
  if(act&&hubAct(t,act))return;
  // a worker (view only) may write the hanger number on a position marked 🚗
  if(t.hasAttribute("data-cell")&&!canEdit()&&S&&d&&ROLE){var cz=t.getAttribute("data-cell").split("|"),pz0=loopModel(d,loop(cz[0])).ps[+cz[2]];if(pz0&&pz0.zav){sheet={type:"zavop",pid:pz0.id,h:+cz[1]};render()}return}
  if(act==="zavop"&&sheet&&sheet.type==="zavop"&&d){var zv=($("#zavIn").value||"").trim(),zk=sheet.pid+"|"+sheet.h;t.disabled=true;
    sb.rpc("save_zav",{u:USEK,c:CREW,day:d.date,k:zk,val:zv}).then(function(r){if(r.error){toast(r.error.message);t.disabled=false;return}sheet=null;toast(T("t_zav"));loadState(true)});return}
  if(act==="crew"&&S){var nc=t.getAttribute("data-v");if(myCrews().indexOf(nc)>=0&&nc!==CREW){setCrew(nc);MSGS=[];USERS=null;AUDIT=null;CONTACTS=[];NEWCODE=null;sheet=null;loadMsgs();loadContacts();render()}return}
  if(act==="cal"){var cdc=currentDay();sheet={type:"cal",m:(cdc?cdc.date:iso(new Date())).slice(0,7)};render();return}
  if(act==="calm"&&sheet&&sheet.type==="cal"){var mp=sheet.m.split("-"),nd=new Date(+mp[0],+mp[1]-1+(+t.getAttribute("data-v")),1);sheet.m=iso(nd).slice(0,7);delete sheet.add;render();return}
  if(act==="cald"&&sheet){var dv=t.getAttribute("data-v");if(dayBy(dv)){cur=dv;saveDay();sheet=null;render();return}
    if(isMistr()){sheet.add=dv;render()}else toast(T("cal_empty"));return}
  if(act==="calno"&&sheet){delete sheet.add;render();return}
  if(act==="caladd"&&sheet&&sheet.add){var ad=sheet.add;if(dayBy(ad)){toast(T("t_exists"));return}addDayAt(ad,t.getAttribute("data-v"));sheet=null;change(T("t_added",{x:fmt(ad)}));return}
  if(t.hasAttribute("data-resolve")){if(canEdit())resolveMsg(+t.getAttribute("data-resolve"));return}
  if(!canEdit()&&!(act&&ROOK[act])&&!t.hasAttribute("data-lang")&&!t.hasAttribute("data-open"))return;
  if(act==="import"){if(!isMistr())return;var raw=($("#impData").value||"").trim(),obj=null;try{obj=JSON.parse(raw)}catch(e10){}
    if(!obj||!obj.loops||!(obj.crewData||(obj.people&&obj.days))){toast(T("imp_bad"));return}
    if(!confirm2("imp",t,T("sure")+(obj.crewData?"":" "+T("imp_crew",{c:CREW}))))return;pendingDel=null;delete obj.savedAt;
    if(!obj.crewData){var one={};CREW_KEYS.forEach(function(k){one[k]=obj[k]||(k==="seed"?{}:[]);delete obj[k]});var all=JSON.parse(JSON.stringify(S.crewData));all[CREW]=one;obj.crewData=all;if(!obj.schedule)obj.schedule=S.schedule}
    S=prepState(obj);change(T("t_imported"));return}
  if(act==="ctadd"){var cn=$("#ctName").value.trim(),cp=$("#ctPhone").value.trim();if(!cn||cp.replace(/\D/g,"").length<9){toast(T("ct_fill"));return}
    sb.from("contacts").insert({usek_id:USEK,crew:CREW,name:cn,phone:cp,role:$("#ctRole").value}).then(function(r){if(r.error){toast(r.error.message);return}CTS=null;loadContacts();toast(T("t_saved_short"));render()});return}
  if(t.hasAttribute("data-ctdel")){var ci=t.getAttribute("data-ctdel");if(!confirm2("c"+ci,t,T("del_q")))return;pendingDel=null;
    sb.from("contacts").delete().eq("id",+ci).then(function(r){if(r.error){toast(r.error.message);return}CTS=null;loadContacts();render()});return}
  if(act==="addPersonDay"){var npn=$("#newPerson").value.trim();if(!npn){toast(T("t_name"));return}var trn=$("#newTrainee").checked;
    var np={id:uid("u"),name:npn,skills:[],active:true,partak:false};if(trn)np.trainee=true;S.people.push(np);
    if(trn){sheet={type:"train",id:np.id};change(T("t_added",{x:npn}),T("t_newperson",{x:npn}))}else{autoPlace(d,np);change(T("t_added",{x:npn}),T("t_newperson",{x:npn}))}return}
  if(t.hasAttribute("data-trainopen")){sheet={type:"train",id:t.getAttribute("data-trainopen")};render();return}
  if(t.hasAttribute("data-mentor")){var mm=t.getAttribute("data-mentor").split("|");d.train=d.train||{};var tnm=person(mm[0]).name;
    if(mm[1]){d.train[mm[0]]=mm[1];if(!loopOf(d,mm[0]))autoPlace(d,person(mm[0]));d.reserve=(d.reserve||[]).filter(function(x){return x!==mm[0]});sheet=null;change(T("t_train",{x:tnm,y:person(mm[1]).name}))}
    else{delete d.train[mm[0]];sheet=null;change(T("t_train_stop",{x:tnm}))}return}
  if(t.hasAttribute("data-traindone")){var tdp=person(t.getAttribute("data-traindone"));delete tdp.trainee;if(d.train)delete d.train[tdp.id];if(!loopOf(d,tdp.id))autoPlace(d,tdp);sheet=null;change(T("t_train_done",{x:tdp.name}));return}
  if(act==="copycode"){try{navigator.clipboard.writeText(newCodeText()).then(function(){toast(T("t_copied"))})}catch(e3){}return}
  if(act==="closecode"){NEWCODE=null;render();return}
  if(act==="jreload"){AUDIT=null;render();return}
  if(act==="ucreate"){var un=$("#uName").value.trim(),ue=$("#uEmail").value.trim(),uph=$("#uPhone").value.trim();if(!un||(ue.indexOf("@")<0&&uph.replace(/\D/g,"").length<9)){toast(T("u_fill"));return}
    var body={action:"create",usek_id:USEK,crew:CREW,name:un,email:ue,phone:uph,role:$("#uRole").value,person_id:$("#uPerson").value||null};
    t.disabled=true;callAdmin(body).then(function(r){NEWCODE={name:un,email:r.email||"",phone:uph,code:r.code};USERS=null;toast(T("u_created"));render();window.scrollTo(0,0)},function(e4){toast(e4.message);t.disabled=false});return}
  if(t.hasAttribute("data-ureset")){var ri=t.getAttribute("data-ureset"),ru=find(USERS,ri);if(!confirm2("r"+ri,t,T("u_reset_q")))return;pendingDel=null;
    callAdmin({action:"reset",id:ri}).then(function(r){NEWCODE={name:ru.name,email:/@example\.com$/.test(ru.email)?"":ru.email,phone:ru.phone,code:r.code};render();window.scrollTo(0,0)},function(e5){toast(e5.message)});return}
  if(t.hasAttribute("data-udel")){var di=t.getAttribute("data-udel");if(!confirm2("u"+di,t,T("del_q")))return;pendingDel=null;
    callAdmin({action:"delete",id:di}).then(function(){USERS=null;toast(T("t_removed"));render()},function(e6){toast(e6.message)});return}
  if(t.hasAttribute("data-lang")){LANG=t.getAttribute("data-lang");langChosen=true;try{localStorage.setItem(LS_LANG,LANG)}catch(e2){}sheet=null;render();return}
  if(t.hasAttribute("data-zavsave")){var zk2=t.getAttribute("data-zavsave"),zv2=$("#zavIn").value.trim();d.zav=d.zav||{};if(zv2)d.zav[zk2]=zv2;else delete d.zav[zk2];sheet=null;change(T("t_zav"));return}
  if(act==="handsave"&&d){d.handover=$("#handIn").value.trim();change(T("t_hand"));return}
  if(t.hasAttribute("data-notesave")||t.hasAttribute("data-noteclear")){var nk2=t.getAttribute("data-notesave")||t.getAttribute("data-noteclear"),nv2=t.hasAttribute("data-notesave")?$("#noteIn").value.trim():"";d.notes=d.notes||{};if(nv2)d.notes[nk2]=nv2;else delete d.notes[nk2];sheet=null;change(nv2?T("t_note"):T("t_removed"));return}
  if(t.hasAttribute("data-clearcell")){var cc=t.getAttribute("data-clearcell").split("|");d.fix=(d.fix||[]).filter(function(f){return !(f.pos===cc[0]&&f.h===+cc[1])});d.fix.push({pos:cc[0],h:+cc[1],id:""});sheet=null;change(T("t_cleared"));return}
  if(t.hasAttribute("data-resfrom")){var rf=t.getAttribute("data-resfrom").split("|"),rh=+rf[1];sheet=null;
    if(rh===1){d.reserve=d.reserve||[];if(d.reserve.indexOf(rf[0])<0)d.reserve.push(rf[0]);change(T("t_res"));return}
    d.away=d.away||{};d.away[rf[0]]={from:rh,to:d.hours,why:"res"};change(T("t_res_from",{x:person(rf[0]).name,h:rh}));return}
  if(t.hasAttribute("data-extsel")){sheet.pos=t.getAttribute("data-extsel");render();return}
  if(act==="extAddSel"){var en3=$("#extNew").value.trim();if(!en3)return;S.extPos=S.extPos||[];if(S.extPos.indexOf(en3)<0)S.extPos.push(en3);sheet.pos=en3;change();return}
  if(act==="extAdd"){var en4=$("#extNew2").value.trim();if(!en4)return;S.extPos=S.extPos||[];if(S.extPos.indexOf(en4)<0)S.extPos.push(en4);change();return}
  if(t.hasAttribute("data-extdel")){var ed=t.getAttribute("data-extdel");S.extPos=(S.extPos||[]).filter(function(x){return x!==ed});change();return}
  if(act==="addHelper"){var hn=$("#newHelper").value.trim();if(!hn){toast(T("t_name"));return}S.helpers=S.helpers||[];S.helpers.push({id:uid("h"),name:hn,team:$("#newHelperTeam").value.trim(),pos:[]});change(T("t_added",{x:hn}));return}
  if(act==="addOut"){S.outgoing=S.outgoing||[];var op=$("#newOut").value;if(op&&!isOut(op))S.outgoing.push({id:uid("o"),pid:op,team:"",note:""});change();return}
  if(t.hasAttribute("data-hpos")){var hp=t.getAttribute("data-hpos").split("|"),hx=find(S.helpers,hp[0]),hi=hx.pos.indexOf(hp[1]);if(hi>=0)hx.pos.splice(hi,1);else hx.pos.push(hp[1]);change();return}
  if(t.hasAttribute("data-delhelper")){var dh=t.getAttribute("data-delhelper");if(!confirm2(dh,t,T("del_q")))return;pendingDel=null;S.helpers=S.helpers.filter(function(x){return x.id!==dh});change();return}
  if(t.hasAttribute("data-delout")){var dout=t.getAttribute("data-delout");S.outgoing=S.outgoing.filter(function(x){return x.id!==dout});change();return}
  if(t.hasAttribute("data-awaywhy")){sheet.why=t.getAttribute("data-awaywhy");render();return}
  if(t.hasAttribute("data-awayopen")){var ao=t.getAttribute("data-awayopen").split("|"),ex2=d.away&&d.away[ao[0]];var f0=ex2?ex2.from:+ao[1];sheet={type:"away",id:ao[0],from:f0,to:ex2?ex2.to:Math.min(d.hours-1,f0+1),why:ex2?ex2.why:(ao[2]||"par"),pos:ex2?ex2.pos:defExt(ao[0])};if(sheet.to<sheet.from)sheet.to=sheet.from;render();return}
  if(t.hasAttribute("data-awayset")){var as=t.getAttribute("data-awayset").split("|"),av=+as[1];if(as[0]==="f"){sheet.from=av;if(sheet.to<av)sheet.to=av}else sheet.to=av-1;render();return}
  if(t.hasAttribute("data-awaysave")){d.away=d.away||{};d.away[sheet.id]={from:sheet.from,to:Math.min(sheet.to,d.hours),why:sheet.why==='vyp'?'vyp':'par'};if(sheet.why==='vyp'&&sheet.pos)d.away[sheet.id].pos=sheet.pos;clearAbsent(d,sheet.id);var an=person(sheet.id).name,aw=d.away[sheet.id];sheet=null;change(T("t_away",{x:an,a:aw.from,b:aw.to}));return}
  if(t.hasAttribute("data-awaydel")){if(d.away)delete d.away[t.getAttribute("data-awaydel")];sheet=null;change(T("t_back_shift"));return}
  if(t.hasAttribute("data-plen")){var pl=t.getAttribute("data-plen").split("|"),zz=pz(d);zz["len"+pl[0]]=+pl[1];change();return}
  if(t.hasAttribute("data-phalf")){pz(d).half=+t.getAttribute("data-phalf");pzCand=null;change();return}
  if(t.hasAttribute("data-prand")){var el2=pzEligible(d,t.getAttribute("data-prand"));if(pzCand&&el2.length>1)el2=el2.filter(function(x){return x.id!==pzCand.id});
    if(!el2.length){toast(T("pz_none_left"));return}var c2=el2[Math.floor(Math.random()*el2.length)];pzCand={id:c2.id,lid:t.getAttribute("data-prand")};render();return}
  if(t.hasAttribute("data-pstart")||t.hasAttribute("data-pmanual")){var sid=t.getAttribute("data-pstart")||t.getAttribute("data-pmanual"),z2=pz(d);if(z2.on[sid])return;
    z2.on[sid]={start:Date.now(),len:z2.half===1?z2.len1:z2.len2,half:z2.half};pzCand=null;change(T("t_pz_go",{x:person(sid).name}));return}
  if(t.hasAttribute("data-pback")){var bid=t.getAttribute("data-pback"),z3=pz(d),o3=z3.on[bid];delete z3.on[bid];var arr=(o3&&o3.half===2)?z3.done2:z3.done1;if(arr.indexOf(bid)<0)arr.push(bid);
    var rec=o3?{id:bid,half:o3.half||1,s:o3.start,e:Date.now(),len:o3.len}:null;if(rec)z3.log.push(rec);
    var msg=T("t_pz_back",{x:person(bid).name});if(rec){var df=(rec.e-rec.s)/1000-rec.len*60;msg+=" · "+(df>0?T("pz_late",{t:mmss(df)}):T("pz_early",{t:mmss(-df)}))}
    change(msg);return}
  if(t.hasAttribute("data-pcancel")){delete pz(d).on[t.getAttribute("data-pcancel")];change();return}
  if(t.hasAttribute("data-pundo")){var pu=t.getAttribute("data-pundo").split("|"),z4=pz(d),k4=pu[1]==="2"?"done2":"done1";z4[k4]=z4[k4].filter(function(x){return x!==pu[0]});z4.log=z4.log.filter(function(r){return !(r.id===pu[0]&&r.half===+pu[1])});change();return}
  if(act==="lang"){sheet={type:"lang"};render();return}
  if(act==="first"){var v=$("#firstDate").value||iso(new Date());S.days.push(newFirstDay(v));cur=v;saveDay();change();return}
  if(act==="newday"){var ds=sortedDays(),nd=newNextDay(ds[ds.length-1]);if(dayBy(nd.date)){toast(T("t_exists"));return}S.days.push(nd);cur=nd.date;saveDay();change(T("t_added",{x:fmt(nd.date)}));return}
  if(act==="prev"||act==="next"){var ds2=sortedDays(),i=ds2.indexOf(d)+(act==="prev"?-1:1);if(ds2[i]){cur=ds2[i].date;saveDay();render()}return}
  if(act==="hplus"){d.hours=Math.min(24,d.hours+1);change();return}
  if(act==="hminus"){d.hours=Math.max(1,d.hours-1);change();return}
  if(act==="dhplus"){S.hours=Math.min(24,(S.hours||7)+1);change();return}
  if(act==="slotmin"){var smv=+t.getAttribute("data-v");if((S.slotMin||60)===smv)return;S.slotMin=smv;S.hours=smv===30?16:7;change(T("hours_new")+": "+S.hours);return}
  if(act==="dhminus"){S.hours=Math.max(1,(S.hours||7)-1);change();return}
  if(act==="redistribute"){autoDistribute(d,false);S.loops.forEach(function(l){dayLoop(d,l.id).offset=0});change(T("t_redis"));return}
  if(act==="copy"){copyDay(d);return}
  if(act==="del"){if(!confirm2("day",t,T("sure")))return;pendingDel=null;S.days.splice(S.days.indexOf(d),1);cur=null;saveDay();change();return}
  if(act==="closesheet"){sheet=null;render();return}
  if(act==="cancelconfirm"){sheet.confirm=null;render();return}
  if(act==="addPk"){var pn=$("#newPk").value.trim();if(!pn)return;var ex=S.people.filter(function(p){return p.name.toLowerCase()===pn.toLowerCase()})[0];
    if(ex){ex.partak=true;ex.active=true}else S.people.push({id:uid("u"),name:pn,skills:S.skills.map(function(s){return s.id}),active:true,partak:true});change(T("pk_added",{x:pn}));return}
  if(act==="addPerson"){var n=$("#newName").value.trim();if(!n)return;S.people.push({id:uid("u"),name:n,skills:S.skills.map(function(s){return s.id}),active:true});change(T("t_check_skills",{x:n}));return}
  if(act==="addSkill"){var sn=$("#newSkill").value.trim();if(!sn)return;S.skills.push({id:uid("s"),name:sn});change();return}
  if(act==="addLoop"){var cols=["#2e7d32","#1565c0","#ef6c00","#6a1b9a","#00838f"];S.loops.push({id:uid("l"),name:T("new_group"),color:cols[S.loops.length%cols.length],positions:[]});change();return}
  if(t.hasAttribute("data-cell")){if(readonly)return;var c=t.getAttribute("data-cell").split("|");sheet={lid:c[0],h:+c[1],s:+c[2]};render();return}
  if(act==="autofill"){S.autoFill=S.autoFill===false;change(S.autoFill?T("t_af_on"):T("t_af_off"));return}
  if(act==="addExtra"){var en=$("#exName").value.trim();if(!en){toast(T("t_name"));return}var X=exDraft,fr=X.from,to1=Math.min(d.hours,fr+X.h1-1);d.extras=d.extras||[];
    d.extras.push({id:uid("x"),name:en,pos:X.pos1,from:fr,to:to1});
    if(X.pos2&&to1<d.hours)d.extras.push({id:uid("x"),name:en,pos:X.pos2,from:to1+1,to:Math.min(d.hours,to1+X.h2)});
    exDraft={name:"",pos1:"",from:1,h1:4,pos2:"",h2:3};change(T("t_added",{x:en}));return}
  if(t.hasAttribute("data-togglecol")){var tp=pos(t.getAttribute("data-togglecol"));d.posOn=d.posOn||{};var nv=!posActive(tp,d);if(nv===!!tp.active)delete d.posOn[tp.id];else d.posOn[tp.id]=nv;change(T(nv?"t_col_on":"t_col_off",{p:tp.name}));return}
  if(t.hasAttribute("data-delextra")){var xid=t.getAttribute("data-delextra");d.extras=(d.extras||[]).filter(function(x){return x.id!==xid});sheet=null;change(T("t_removed"));return}
  if(t.hasAttribute("data-setpartak")){var sp=t.getAttribute("data-setpartak");d.partak=sp==="__none"?null:sp;if(d.partak)d.reserve=(d.reserve||[]).filter(function(x){return x!==sp});sheet=null;change(d.partak?T("t_partak",{x:person(d.partak).name}):T("t_nopartak"));return}
  if(t.hasAttribute("data-unreserve")){var ur=t.getAttribute("data-unreserve");d.reserve=(d.reserve||[]).filter(function(x){return x!==ur});change(T("t_back"));return}
  if(t.hasAttribute("data-partakflag")){var pf=person(t.getAttribute("data-partakflag"));pf.partak=!pf.partak;change();return}
  if(t.hasAttribute("data-pick")){var pv=t.getAttribute("data-pick");if(pv==="__res"){pick(d,pv);return}sheet.confirm=pv;render();return}
  if(t.hasAttribute("data-confirm")){var mode2=t.getAttribute("data-confirm"),pid2=sheet.confirm;sheet.confirm=null;
    if(mode2==="swap"){pick(d,pid2);return}
    var psid=loopModel(d,loop(sheet.lid)).ps[sheet.s].id,hh=sheet.h;
    d.fix=(d.fix||[]).filter(function(f){return !(f.pos===psid&&f.h===hh)});d.fix.push({pos:psid,h:hh,id:pid2});sheet=null;change(T("t_set_hour",{h:hh+1}));return}
  if(t.hasAttribute("data-leave")){var lid=t.getAttribute("data-leave"),lh=sheet.h+1;sheet=null;
    if(lh===1){setAbsent(d,lid,"abs");change(T("t_absent",{x:person(lid).name,r:T("abs_s_abs")}));return}
    d.leave=d.leave||{};d.leave[lid]=lh;change(T("t_leaves",{x:person(lid).name,h:lh}));return}
  if(t.hasAttribute("data-unleave")){var ul=t.getAttribute("data-unleave");if(d.leave)delete d.leave[ul];change(T("t_back_shift"));return}
  if(t.hasAttribute("data-unfix")){var uf=t.getAttribute("data-unfix").split("|");d.fix=(d.fix||[]).filter(function(f){return !(f.pos===uf[0]&&f.h===+uf[1])});sheet=null;change(T("t_removed"));return}
  if(t.hasAttribute("data-open")){cur=t.getAttribute("data-open");saveDay();location.hash="day";return}
  if(t.hasAttribute("data-skill")){var x=t.getAttribute("data-skill").split("|"),p=person(x[0]),j=p.skills.indexOf(x[1]);if(j>=0)p.skills.splice(j,1);else p.skills.push(x[1]);change();return}
  if(t.hasAttribute("data-toggleperson")){var pp=person(t.getAttribute("data-toggleperson"));pp.active=!pp.active;change();return}
  if(t.hasAttribute("data-delperson")){var id=t.getAttribute("data-delperson");if(!confirm2(id,t,T("del_q")))return;pendingDel=null;S.people=S.people.filter(function(p){return p.id!==id});S.days.forEach(function(dd){for(var k in dd.loops)dd.loops[k].people=dd.loops[k].people.filter(function(x){return x!==id})});change();return}
  if(t.hasAttribute("data-togglepos")){var po=pos(t.getAttribute("data-togglepos"));po.active=!po.active;change(po.active?T("t_pos_on"):T("t_pos_off"));return}
  if(t.hasAttribute("data-delpos")){var pi=t.getAttribute("data-delpos");if(!confirm2(pi,t,T("del_q")))return;pendingDel=null;S.positions=S.positions.filter(function(p){return p.id!==pi});S.loops.forEach(function(l){l.positions=l.positions.filter(function(x){return x!==pi})});change();return}
  if(t.hasAttribute("data-up")||t.hasAttribute("data-down")){var u=(t.getAttribute("data-up")||t.getAttribute("data-down")).split("|"),lp=loop(u[0]).positions,a=+u[1],b=t.hasAttribute("data-up")?a-1:a+1;var tmp=lp[a];lp[a]=lp[b];lp[b]=tmp;change();return}
  if(t.hasAttribute("data-addpos")){if(!S.skills.length){toast(T("need_skill"));return}var nl2=loop(t.getAttribute("data-addpos")),np={id:uid("p"),code:"",name:T("new_pos_name"),skill:S.skills[0]?S.skills[0].id:"",active:true};S.positions.push(np);nl2.positions.push(np.id);change();return}
  if(t.hasAttribute("data-delloop")){var dl=t.getAttribute("data-delloop");if(!confirm2(dl,t,T("del_group")))return;pendingDel=null;S.loops=S.loops.filter(function(l){return l.id!==dl});change();return}
});
document.addEventListener("change",function(e){
  var t=e.target,d=currentDay();
  if(t.classList&&t.classList.contains("nuM")){hubDraftRead();render();return}
  if(t.hasAttribute("data-humistr")){var hm=t.getAttribute("data-humistr").split("|");callAdmin({action:"usek_mistr",usek_id:hm[0],crew:hm[1]||"A",mistr_id:t.value||null}).then(function(){toast(T("t_saved_short"));loadHub()},function(e){toast(e.message)});return}
  if(t.id==="jDay"){jFilter.day=t.value;render();return}
  if(t.id==="jWho"){jFilter.who=t.value;render();return}
  if(t.hasAttribute("data-uphone")){callAdmin({action:"update",id:t.getAttribute("data-uphone"),phone:t.value}).then(function(){USERS=null;loadContacts();toast(T("t_saved_short"));render()},function(e7){toast(e7.message)});return}
  if(t.hasAttribute("data-urole")){callAdmin({action:"update",id:t.getAttribute("data-urole"),role:t.value}).then(function(){USERS=null;loadContacts();toast(T("t_saved_short"));render()},function(e8){toast(e8.message)});return}
  if(t.hasAttribute("data-uperson")){callAdmin({action:"update",id:t.getAttribute("data-uperson"),person_id:t.value||null}).then(function(){USERS=null;toast(T("t_saved_short"));render()},function(e9){toast(e9.message)});return}
  if(!canEdit())return;
  if(t.hasAttribute("data-member")){
    var id=t.getAttribute("data-member"),v=t.value,lo=loopOf(d,id),nm=person(id).name;
    if(v==="__train"){sheet={type:"train",id:id};render();return}
    if(d.train&&d.train[id]&&v!=="__train")delete d.train[id];
    if(v==="__vyp"){sheet={type:"away",id:id,why:"vyp",from:1,to:d.hours,pos:defExt(id)};render();return}
    if(v==="__away"){sheet={type:"away",id:id,from:(d.away&&d.away[id])?d.away[id].from:1,to:(d.away&&d.away[id])?d.away[id].to:Math.min(d.hours-1,4)};if(sheet.to<sheet.from)sheet.to=sheet.from;render();return}
    clearAbsent(d,id);
    d.reserve=(d.reserve||[]).filter(function(x){return x!==id});
    if(d.partak===id&&v!=="__partak")d.partak=null;
    if(v.indexOf("__leave")===0){d.leave=d.leave||{};d.leave[id]=+v.slice(7);change(T("t_leaves",{x:nm,h:v.slice(7)}));return}
    if(d.leave)delete d.leave[id];
    if(v.indexOf("__abs_")===0){var why=v.slice(6);setAbsent(d,id,why);change(T("t_absent",{x:nm,r:T("abs_s_"+why)}));return}
    if(v==="__res"){d.reserve.push(id);change(T("t_res"));return}
    if(v==="__partak"){d.partak=id;change(T("t_partak",{x:nm}));return}
    if(lo&&lo.lid===v){change();return}
    if(lo)d.loops[lo.lid].people.splice(lo.j,1);
    if(v)dayLoop(d,v).people.push(id);
    change(v?T("t_moved",{x:nm,g:gname(loop(v))}):null);return;
  }
  if(t.id==="exName"){exDraft.name=t.value.trim();var hk=helperByName(exDraft.name);if(hk&&hk.pos.length){exDraft.pos1=hk.pos[0];exDraft.pos2=hk.pos[1]||""}render();return}
  if(t.hasAttribute("data-exf")){var f=t.getAttribute("data-exf");exDraft[f]=(f==="pos1"||f==="pos2")?t.value:+t.value;render();return}
  if(t.hasAttribute("data-hname")){var hh2=find(S.helpers,t.getAttribute("data-hname"));hh2.name=t.value.trim()||hh2.name;change();return}
  if(t.hasAttribute("data-hteam")){find(S.helpers,t.getAttribute("data-hteam")).team=t.value.trim();change();return}
  if(t.hasAttribute("data-oteam")){find(S.outgoing,t.getAttribute("data-oteam")).team=t.value.trim();change();return}
  if(t.hasAttribute("data-onote")){find(S.outgoing,t.getAttribute("data-onote")).note=t.value.trim();change();return}
  if(t.hasAttribute("data-rename")){var p=person(t.getAttribute("data-rename"));p.name=t.value.trim()||p.name;change();return}
  if(t.hasAttribute("data-pcode")){pos(t.getAttribute("data-pcode")).code=t.value.trim();change();return}
  if(t.hasAttribute("data-pname")){var q=pos(t.getAttribute("data-pname"));q.name=t.value.trim()||q.name;change();return}
  if(t.hasAttribute("data-pskill")){pos(t.getAttribute("data-pskill")).skill=t.value;change();return}
  if(t.hasAttribute("data-pzav")){var pz2=pos(t.getAttribute("data-pzav"));pz2.zav=t.checked;if(!pz2.every)pz2.every=1;change();return}
  if(t.hasAttribute("data-pevery")){pos(t.getAttribute("data-pevery")).every=+t.value;change();return}
  if(t.hasAttribute("data-slot")){var sp2=t.getAttribute("data-slot").split("|"),sv=t.value.trim();if(/^\d{1,2}:\d{2}$/.test(sv)){S.schedule.slots[sp2[0]][sp2[1]]=sv;change()}else{toast("hh:mm");render()}return}
  if(t.hasAttribute("data-crewslot")){var tdy=iso(new Date()),an={week:mondayOf(tdy)};CREW_IDS.forEach(function(c){an[c]=slotOf(c,tdy)});an[t.getAttribute("data-crewslot")]=t.value;S.schedule.anchor=an;change();return}
  if(t.hasAttribute("data-lname")){var l=loop(t.getAttribute("data-lname"));var nv=t.value.trim();if(nv&&nv!==gname(l))l.name=nv;change();return}
  if(t.hasAttribute("data-addexisting")){if(!t.value)return;loop(t.getAttribute("data-addexisting")).positions.push(t.value);change();return}
  if(t.id==="startTime"){var st=t.value.trim();S.startTime=/^\d{1,2}(:\d{2})?$/.test(st)?st:"";change();return}
});
function saveDay(){if(!USEK)return;try{if(cur)localStorage.setItem(LS_DAY+USEK+CREW,cur);else localStorage.removeItem(LS_DAY+USEK+CREW)}catch(e){}}
function copyDay(d){
  var lines=[T("cp_title",{d:fmt(d.date)})];
  if(d.partak&&person(d.partak))lines.push("★ "+T("partak")+": "+person(d.partak).name);
  for(var hr=0;hr<d.hours;hr++){var parts=[];
    var dh=dayHour(d,hr);S.loops.forEach(function(l){var m=loopModel(d,l);for(var s=0;s<m.L;s++){var ps=m.ps[s],ex=extraAt(d,ps.id,hr),p=person(dh.by[ps.id]);var nn=noteOf(d,ps.id,hr),tr=p?(traineesAt(d,hr)[p.id]||[]):[];parts.push(ps.name+": "+(ex?ex.name:(p?p.name:"—"))+(tr.length?" + 🎓"+tr.map(function(x){return person(x).name}).join(", "):"")+(nn?" ("+nn+")":""))}});
    if(dh.free.length)parts.push(T("cp_free")+": "+dh.free.map(function(id){return person(id).name}).join(", "));
    lines.push("",T("hour",{n:hr+1})+": "+parts.join(", "))}
  var rs=[];(d.reserve||[]).concat(autoReserve(d)).forEach(function(id){if(present(d,id)&&id!==d.partak)rs.push(person(id).name)});
  if(rs.length)lines.push("",T("reserve")+": "+rs.join(", "));
  var ab=(d.absent||[]).map(function(id){var p=person(id);return p?p.name+" ("+T("abs_s_"+absWhy(d,id))+")":""}).filter(Boolean);
  if(ab.length)lines.push(T("cp_absent")+": "+ab.join(", "));
  var vy=[];for(var ak in (d.away||{})){var aw=d.away[ak];if(aw.why==="vyp"&&person(ak))vy.push(person(ak).name+" → "+(aw.pos||"?")+" ("+T("away_short",{a:aw.from,b:aw.to})+")")}
  if(vy.length)lines.push("↗ "+T("why_vyp")+": "+vy.join(", "));
  var txt=lines.join("\n");
  try{navigator.clipboard.writeText(txt).then(function(){toast(T("t_copied"))},function(){toast(T("t_copyfail"))})}catch(e){toast(T("t_copyfail"))}
}
/* ---------- roles, login, messages, users, journal ---------- */
var installEvt=null;
window.addEventListener("beforeinstallprompt",function(e){e.preventDefault();installEvt=e;render()});
window.addEventListener("appinstalled",function(){installEvt=null;render()});
function isStandalone(){return (window.matchMedia&&matchMedia("(display-mode: standalone)").matches)||navigator.standalone===true}
function isIOS(){return /iphone|ipad|ipod/i.test(navigator.userAgent)}
function viewInstall(){
  if(isStandalone())return "";
  if(installEvt)return '<div class="card instcard row"><span class="sp">📲 '+T("inst_q")+'</span><button class="pri" data-act="install">'+T("inst_btn")+'</button></div>';
  if(isIOS())return '<div class="card instcard">📲 '+T("inst_ios")+'</div>';
  return "";
}
function roleName(r){return T("role_"+r)}
function allowedTabs(){
  var t=[["rotation","tab_day"],["zav","tab_zav"],["history","tab_days"],["msgs","tab_msgs"]];
  if(canEdit())t=t.concat([["people","tab_people"],["positions","tab_pos"],["help","tab_help"]]);
  if(isMistr())t=t.concat([["users","tab_users"],["journal","tab_journal"]]);
  return t;
}
function tab(){var h=location.hash.replace("#","");var ok=allowedTabs().map(function(x){return x[0]});return ok.indexOf(h)>=0?h:"rotation"}
function openMsgs(){return MSGS.filter(function(m){return !m.resolved_at}).length}
function render(){
  document.documentElement.lang=LANG;
  if(!sheet&&!langChosen)sheet={type:"lang",first:true};
  if(boot==="hub"){renderHub();return}
  if(boot!=="ready"){document.getElementById("app").innerHTML=viewBoot()+viewSheet()+'<div id="toast" class="toast"></div>';return}
  readonly=!canEdit();
  var t=tab(),html="",cd=currentDay();
  if(t==="rotation"&&!sheet&&cd&&cd.partak===undefined&&canEdit()&&S.people.some(function(p){return p.active&&p.partak&&present(cd,p.id)}))sheet={type:"partak"};
  var badge=canEdit()&&openMsgs()?' <span class="badge">'+openMsgs()+'</span>':'';
  html+='<header><h1><span>'+(isBoss()?'<button class="langbtn" data-act="hub" title="'+T("hub_back")+'">←</button> ':'')+'Hala M13 <span class="usek">úsek '+esc(USEKNAME||USEK)+' · '+CREW+'</span></span><span class="row" style="gap:6px"><span id="status"></span><button class="langbtn" data-act="lang">🌐 '+LANG.toUpperCase()+'</button><button class="langbtn" data-act="logout" title="'+T("logout")+'">⎋</button></span></h1>'+
    '<div class="whoami">'+esc(PROFILE.name)+' · '+roleName(ROLE)+'</div><nav>'+
    allowedTabs().map(function(x){return '<a href="#'+(x[0]==="rotation"?"day":x[0])+'" class="'+(t===x[0]?"on":"")+'">'+T(x[1])+(x[0]==="msgs"?badge:"")+'</a>'}).join("")+'</nav></header><main>';
  html+=viewInstall();
  if(t==="rotation"||t==="history"||t==="people"||t==="zav")html+=viewCrewBar();
  if(t==="rotation")html+=viewPartaci(false)+viewDay();
  if(t==="zav")html+=viewZav();
  if(t==="history")html+=viewHistory();
  if(t==="msgs")html+=viewMsgs();
  if(t==="people")html+=viewPeople();
  if(t==="positions")html+=viewPositions();
  if(t==="help")html+=viewHelp();
  if(t==="users")html+=viewUsers();
  if(t==="journal")html+=viewJournal();
  html+='</main>'+viewSheet()+'<div id="toast" class="toast"></div>';
  var y=window.scrollY;
  document.getElementById("app").innerHTML=html;
  window.scrollTo(0,y);
  setStatus(statusKey);updTimers();
}
function viewBoot(){
  var h='<div class="bootwrap"><div class="card bootcard"><div class="row"><b class="sp" style="font-size:20px">'+esc(T("app_short"))+'</b><button class="langbtn dark" data-act="lang">🌐 '+LANG.toUpperCase()+'</button></div>';
  if(boot==="loading")h+='<p class="mute">'+T("loading")+'</p>';
  if(boot==="noconfig")h+='<p>'+T("noconfig")+'</p>';
  if(boot==="error")h+='<p class="warn">'+esc(bootErr)+'</p><button class="pri" data-act="retry">'+T("retry")+'</button> '+(isBoss()?'<button data-act="hub">← '+T("hub_back")+'</button> ':'')+'<button data-act="logout">'+T("logout")+'</button>';
  if(boot==="login"){
    h+=viewInstall();
    h+='<div class="seg" style="margin:8px 0 4px"><button class="'+(loginTab==="usek"?"on":"")+'" data-act="ltab" data-v="usek">'+T("lg_tab_usek")+'</button><button class="'+(loginTab==="me"?"on":"")+'" data-act="ltab" data-v="me">'+T("lg_tab_me")+'</button></div>';
    if(loginTab==="usek")h+='<p class="mute" style="margin:6px 0 12px">'+T("lg_intro_usek")+'</p>'+
      '<label class="lbl">'+T("lg_usek_no")+'</label><input type="text" id="lgUsek" autocomplete="username" placeholder="1.1">'+
      '<label class="lbl">'+T("hub_code_lbl")+'</label><input type="text" id="lgCode" autocomplete="current-password" autocapitalize="characters" placeholder="ABC-123" style="letter-spacing:2px;font-weight:700">';
    else h+='<p class="mute" style="margin:6px 0 12px">'+T("lg_intro")+'</p>'+
      '<label class="lbl">'+T("lg_id")+'</label><input type="text" id="lgId" autocomplete="username" inputmode="email" placeholder="jmeno@email.cz / +420 …">'+
      '<label class="lbl">'+T("lg_code")+'</label><input type="text" id="lgCode" autocomplete="current-password" autocapitalize="off" autocorrect="off" spellcheck="false" placeholder="XXXX-XXXX" style="letter-spacing:2px;font-weight:700">';
    h+=''+
      (loginErr?'<p class="warn">'+esc(loginErr)+'</p>':'')+
      '<button class="pri" style="width:100%;margin-top:12px" data-act="login" '+(loginBusy?"disabled":"")+'>'+T(loginBusy?"loading":"lg_btn")+'</button>'+
      '<p class="mute" style="margin:12px 0 0">'+T("lg_hint")+'</p>';
  }
  return h+'</div></div>';
}
function normCode(c){c=String(c||"").toUpperCase().replace(/[^A-Z0-9]/g,"");return c.length===8?c.slice(0,4)+"-"+c.slice(4):c}
function doLogin(){
  if(loginTab==="usek"){
    var k=usekKey($("#lgUsek").value),pw=String($("#lgCode").value||"").toUpperCase().replace(/[^A-Z0-9]/g,"");
    if(!k||!pw){loginErr=T("lg_fill");render();return}
    loginBusy=true;loginErr="";render();
    sb.rpc("usek_login_emails",{k:k}).then(function(r){
      var list=(r.data||[]).map(function(x){return typeof x==="string"?x:x.usek_login_emails}).filter(Boolean);
      if(!list.length)throw new Error(T("lg_no_usek"));
      var i=0;function next(){if(i>=list.length)return Promise.resolve({error:{message:"wrong"}});return sb.auth.signInWithPassword({email:list[i++],password:pw}).then(function(x){return x.error?next():x})}
      return next();
    }).then(function(r){loginBusy=false;if(r.error)throw new Error(T("lg_wrong"));afterLogin()})
      .catch(function(e){loginBusy=false;loginErr=e.message||String(e);render()});
    return;
  }
  var raw=($("#lgCode").value||"").trim(),id=($("#lgId").value||"").trim(),code=normCode(raw);
  if(!id||!code){loginErr=T("lg_fill");render();return}
  loginBusy=true;loginErr="";render();
  var getEmail=id.indexOf("@")>=0?Promise.resolve(id):sb.rpc("login_email",{ident:id}).then(function(r){return r.data||null});
  getEmail.then(function(email){
    if(!email)throw new Error(T("lg_unknown"));
    // a code from the app (XXXX-XXXX, any case/spaces) or a password typed exactly as set in Supabase
    return sb.auth.signInWithPassword({email:email,password:raw}).then(function(r){
      return (r.error&&code!==raw)?sb.auth.signInWithPassword({email:email,password:code}):r});
  }).then(function(r){
    loginBusy=false;
    if(r.error)throw new Error(T("lg_wrong"));
    afterLogin();
  }).catch(function(e){loginBusy=false;loginErr=e.message||String(e);render()});
}
function afterLogin(){
  boot="loading";render();
  sb.auth.getUser().then(function(r){
    var u=r.data&&r.data.user;if(!u){boot="login";render();return}
    return sb.from("profiles").select("*").eq("id",u.id).single().then(function(p){
      if(p.error||!p.data){boot="error";bootErr=T("no_profile");render();return}
      PROFILE=p.data;GROLE=p.data.role;
      if(isBoss()){var last=null;try{last=localStorage.getItem(LS_LAST)}catch(e){}
        return loadHub().then(function(){if(last&&USEKS&&USEKS.some(function(x){return x.id===last}))openUsek(last);else{boot="hub";render()}})}
      if(!p.data.usek_id){boot="error";bootErr=T("no_profile");render();return}
      ROLE=p.data.role;return openUsek(p.data.usek_id);
    });
  });
}
function openUsek(id){
  chans.forEach(function(c){sb.removeChannel(c)});chans=[];
  USEK=id;S=null;VER=0;MSGS=[];CONTACTS=[];USERS=null;AUDIT=null;CTS=null;NEWCODE=null;sheet=null;dirty=false;pendingSum=[];USEKNAME="";
  if(isBoss()){ROLE="mistr";try{localStorage.setItem(LS_LAST,id)}catch(e){}var x=USEKS&&find(USEKS,id);if(x)USEKNAME=x.name}
  CREW_SET=false;CREWROLES={A:null,B:null,C:null};try{CREW=localStorage.getItem("hala_crew_"+id)||"A"}catch(e){CREW="A"}
  cur=null;try{cur=localStorage.getItem(LS_DAY+id+CREW)}catch(e){}
  location.hash="";boot="loading";render();
  try{var c=JSON.parse(localStorage.getItem(LS_CACHE+USEK)||"null");if(c&&c.S&&c.R){S=prepState(c.S);VER=c.VER;CREWROLES=c.R;if(myCrews().indexOf(CREW)<0)CREW=myCrews()[0]||"A";ROLE=CREWROLES[CREW]||ROLE;boot="ready";render()}}catch(e){}
  return loadState(true).then(function(){subscribe();loadMsgs();loadContacts();refreshPush()});
}
function backToHub(){
  if(dirty){clearTimeout(saveTimer);save()}
  chans.forEach(function(c){sb.removeChannel(c)});chans=[];
  try{localStorage.removeItem(LS_LAST)}catch(e){}
  USEK=null;S=null;ROLE=null;NEWCODE=null;sheet=null;location.hash="";boot="hub";render();loadHub();
}
function loadHub(){
  var a=sb.rpc("my_useky").then(function(r){USEKS=r.error?[]:(r.data||[]);if(r.error)toast(r.error.message)});
  var b=GROLE==="admin"?sb.rpc("list_mistri").then(function(r){MISTRI=r.error?[]:(r.data||[])}):Promise.resolve();
  return Promise.all([a,b]).then(function(){if(boot==="hub")render()});
}
function renderHub(){
  var h='<header><h1><span>Hala M13</span><span class="row" style="gap:6px"><span id="status"></span><button class="langbtn" data-act="lang">🌐 '+LANG.toUpperCase()+'</button><button class="langbtn" data-act="logout" title="'+T("logout")+'">⎋</button></span></h1>'+
    '<div class="whoami">'+esc(PROFILE.name)+' · '+roleName(GROLE)+' <span style="opacity:.6">· v8</span></div></header><main>'+viewInstall()+viewHub()+'</main>'+viewSheet()+'<div id="toast" class="toast"></div>';
  var y=window.scrollY;document.getElementById("app").innerHTML=h;window.scrollTo(0,y);
}
function viewNewCode(){
  var login=NEWCODE.email||NEWCODE.phone||"",body=T("mail_body",{name:NEWCODE.name,url:appUrl(),email:login,code:NEWCODE.code});
  return '<div class="card newcode"><h2>🔑 '+T("code_for",{name:esc(NEWCODE.name)})+'</h2><div class="bigcode">'+esc(NEWCODE.code)+'</div>'+
    '<p class="mute">'+T("code_hint")+'</p><div class="row">'+(NEWCODE.email?'<a class="btn pri sp" href="mailto:'+encodeURIComponent(NEWCODE.email)+'?subject='+encodeURIComponent(T("mail_subj"))+'&body='+encodeURIComponent(body)+'">✉ '+T("code_mail")+'</a>':'')+
    '<button class="sp" data-act="copycode">⧉ '+T("copy_short")+'</button><button data-act="closecode">✕</button></div></div>';
}
function newCodeText(){var login=NEWCODE.email||NEWCODE.phone||"";return T("mail_body",{name:NEWCODE.name,url:appUrl(),email:login,code:NEWCODE.code})}
function hubDraftRead(){var a=$("#nuName");if(!a)return;HUBNEW.name=a.value;HUBNEW.nm=HUBNEW.nm||{};CREW_IDS.forEach(function(c){var s=$("#nuM"+c);if(s)HUBNEW.mistrs[c]=s.value;var n=$("#nuMN"+c),k=$("#nuMK"+c);if(n)HUBNEW.nm[c]={n:n.value,k:k?k.value:""}})}
function viewNewCodes(){return NEWCODES.map(function(nc,i){var login=nc.email||nc.phone||"",body=T("mail_body",{name:nc.name,url:appUrl(),email:login,code:nc.code});
  return '<div class="card newcode"><h2>🔑 '+T("code_for",{name:esc(nc.name)})+(nc.what?' <span class="mute">· '+esc(nc.what)+'</span>':'')+'</h2><div class="bigcode">'+esc(nc.code)+'</div>'+
    '<p class="mute">'+T("code_hint")+'</p><div class="row">'+(nc.email?'<a class="btn pri sp" href="mailto:'+encodeURIComponent(nc.email)+'?subject='+encodeURIComponent(T("mail_subj"))+'&body='+encodeURIComponent(body)+'">✉ '+T("code_mail")+'</a>':'')+
    '<button class="sp" data-act="copycodes" data-i="'+i+'">⧉ '+T("copy_short")+'</button><button data-act="closecodes" data-i="'+i+'">✕</button></div></div>'}).join("")}
function viewHub(){
  var h=(HUBERR?'<div class="card" style="border:2px solid #c0392b"><div class="row"><b class="sp" style="color:#c0392b">⚠ '+esc(HUBERR)+'</b><button class="sm" data-act="huberr">✕</button></div></div>':'')+(NEWCODE?viewNewCode():'')+viewNewCodes();
  if(USEKS===null)return h+'<div class="card mute">'+T("loading")+'</div>';
  h+='<h2 class="sect">'+T("hub_useky")+'</h2>';
  if(!USEKS.length)h+='<div class="card mute">'+T("hub_none")+'</div>';
  USEKS.forEach(function(u){
    var cr=u.crews||[];
    h+='<div class="card usekcard"><div class="row"><span class="sp"><b style="font-size:17px">úsek '+esc(u.name)+'</b>'+
      '<div class="mute">'+(cr.map(function(k){return k.partaky?k.crew+": "+k.partaky:""}).filter(Boolean).join(" · ")||"—")+' · '+(u.npos?T("hub_stat",{p:u.npos,d:u.ndays}):T("hub_empty"))+'</div></span><button class="pri" data-act="uopen" data-u="'+esc(u.id)+'">'+T("hub_open")+'</button></div>';
    cr.forEach(function(k){
      h+='<div class="row" style="margin-top:8px"><span class="mute" style="min-width:70px">'+T("crew_l")+' '+k.crew+':</span>'+(k.code&&k.has_login?'<span class="codechip">'+esc(k.code)+'</span><button class="sm" data-act="ushare" data-u="'+esc(u.id)+'" data-c="'+k.crew+'">📋</button>':'<span class="warn">'+T("hub_codes_none")+'</span>')+
        '<span class="sp"></span><button class="sm" data-act="ucode" data-u="'+esc(u.id)+'" data-c="'+k.crew+'" title="'+T("hub_newcode")+'">🔑</button></div>'+
        (!k.partaky?'<div class="row" style="margin:0 0 4px"><span class="warn sp">★ '+T("hub_nopk")+'</span><button class="sm" data-act="uopenc" data-u="'+esc(u.id)+'" data-c="'+k.crew+'">'+T("hub_pk_go")+'</button></div>':'')+
        (GROLE==="admin"?'<div class="row" style="margin:2px 0 4px"><span class="mute" style="min-width:70px">'+T("hub_mistr")+'</span><select data-humistr="'+esc(u.id)+'|'+k.crew+'" style="flex:1;max-width:none"><option value="">—</option>'+(MISTRI||[]).map(function(m){return '<option value="'+m.id+'" '+(m.id===k.mistr_id?"selected":"")+'>'+esc(m.name)+'</option>'}).join("")+'</select></div>':'');
    });
    h+=(u.all_mine?'<div class="row" style="margin-top:8px"><span class="sp"></span><button class="sm danger" data-act="udelusek" data-u="'+esc(u.id)+'">✕ '+T("hub_del")+'</button></div>':'')+'</div>';
  });
  var D=HUBNEW;
  if(GROLE==="admin"){
    h+='<div class="card"><h2>＋ '+T("hub_new")+'</h2><label class="lbl">1 · '+T("hub_name")+'</label><input type="text" id="nuName" value="'+esc(D.name)+'" placeholder="3.2" inputmode="decimal">'+
      '<label class="lbl">2 · '+T("hub_mistr_each")+'</label>';
    CREW_IDS.forEach(function(c){var v=D.mistrs[c]||"",nm=(D.nm&&D.nm[c])||{n:"",k:""};
      h+='<div class="row" style="margin-top:6px;gap:6px"><span class="mute" style="min-width:70px">'+T("crew_l")+' '+c+'</span><select id="nuM'+c+'" class="nuM" style="flex:1;max-width:none"><option value="">'+T("hub_nomistr")+'</option>'+
        (MISTRI||[]).map(function(m){return '<option value="'+m.id+'" '+(m.id===v?"selected":"")+'>'+esc(m.name)+'</option>'}).join("")+
        '<option value="__new" '+(v==="__new"?"selected":"")+'>'+T("hub_newmistr")+'</option></select></div>';
      if(v==="__new")h+='<div class="row" style="margin:4px 0 0 76px;gap:6px"><input type="text" id="nuMN'+c+'" value="'+esc(nm.n)+'" placeholder="'+T("hub_nm_name")+'" style="flex:1;min-width:120px"><input type="text" id="nuMK'+c+'" value="'+esc(nm.k)+'" placeholder="'+T("hub_nm_contact")+'" style="flex:1;min-width:150px" autocapitalize="off"></div>';
    });
    h+='<button class="pri" style="width:100%;margin-top:14px" data-act="hcreate">'+T("hub_create")+'</button><p class="mute" style="margin:8px 0 0">'+T("hub_new_hint2")+'</p></div>';
  }
  if(GROLE==="admin"){
    h+='<h2 class="sect">'+T("hub_mistri")+'</h2><div class="card">';
    if(MISTRI&&!MISTRI.length)h+='<p class="mute">—</p>';
    (MISTRI||[]).forEach(function(m){h+='<div class="mrow"><span class="sp"><b>'+esc(m.name)+'</b> <span class="mute">· '+T("hub_cntc",{n:m.nsmen})+'</span><br><span class="mute">'+esc(/@example\.com$/.test(m.email)?"":m.email)+(m.phone?' '+esc(m.phone):'')+'</span></span>'+
      '<button class="sm" data-act="mreset" data-v="'+m.id+'">🔑</button><button class="sm danger" data-act="mdel" data-v="'+m.id+'">✕</button></div>'});
    h+='<label class="lbl">'+T("m_add")+'</label><input type="text" id="mName" placeholder="'+T("name")+'"><div class="row" style="margin-top:6px"><input type="email" id="mEmail" placeholder="E-mail" style="flex:1;min-width:150px"><input type="tel" id="mPhone" placeholder="'+T("phone")+'" style="flex:1;min-width:130px"></div>'+
      '<button class="pri" style="width:100%;margin-top:10px" data-act="madd">'+T("m_create")+'</button><p class="mute" style="margin:8px 0 0">'+T("m_hint")+'</p></div>';
  }
  return h;
}
function hubAct(t,act){
  if(act==="ltab"){loginTab=t.getAttribute("data-v");loginErr="";render();return true}
  if(act==="hub"){backToHub();return true}
  if(!isBoss()||boot!=="hub")return false;
  var uid2=t.getAttribute("data-u"),uu=uid2&&USEKS&&find(USEKS,uid2),busy=function(){t.disabled=true;HUBERR=""},fail=function(e){toast(e.message);t.disabled=false};
  if(act==="huberr"){HUBERR="";render();return true}
  if(act==="uopen"&&uu){openUsek(uu.id);return true}
  if(act==="uopenc"&&uu){try{localStorage.setItem("hala_crew_"+uu.id,t.getAttribute("data-c"))}catch(e){}openUsek(uu.id);return true}
  if(act==="copycodes"){var ci=NEWCODES[+t.getAttribute("data-i")];if(ci){var lg=ci.email||ci.phone||"";try{navigator.clipboard.writeText(T("mail_body",{name:ci.name,url:appUrl(),email:lg,code:ci.code})).then(function(){toast(T("t_copied"))})}catch(e){}}return true}
  if(act==="closecodes"){NEWCODES.splice(+t.getAttribute("data-i"),1);render();return true}
  var tc=t.getAttribute("data-c"),kc=uu&&tc&&(uu.crews||[]).filter(function(x){return x.crew===tc})[0];
  if(act==="ushare"&&uu&&kc){var txt=T("hub_share",{u:uu.name+" · "+T("crew_l")+" "+tc,url:appUrl(),c:kc.code});try{navigator.clipboard.writeText(txt).then(function(){toast(T("t_copied"))},function(){toast(T("t_copyfail"))})}catch(e){toast(T("t_copyfail"))}return true}
  if(act==="ucode"&&uu&&kc){if(!confirm2("uc"+uu.id+tc,t,T("hub_newcode")+"?"))return true;pendingDel=null;busy();callAdmin({action:"usek_code",usek_id:uu.id,crew:tc}).then(function(){toast(T("hub_codechg"));loadHub()},fail);return true}
  if(act==="udelusek"&&uu&&uu.all_mine){if(!confirm2("ud"+uu.id,t,T("hub_del_q")))return true;pendingDel=null;busy();callAdmin({action:"delete_usek",usek_id:uu.id}).then(function(){toast(T("t_removed"));loadHub()},fail);return true}
  if(act==="hcreate"&&GROLE==="admin"){hubDraftRead();var D=HUBNEW,need=[];
    if(!usekKey(D.name)){toast(T("hub_err_name"));return true}
    for(var ci2=0;ci2<CREW_IDS.length;ci2++){var cc=CREW_IDS[ci2];if(D.mistrs[cc]!=="__new")continue;var nm=(D.nm&&D.nm[cc])||{},nn=(nm.n||"").trim(),kk=(nm.k||"").trim();
      if(!nn||(kk.indexOf("@")<0&&kk.replace(/\D/g,"").length<9)){toast(T("hub_err_nm",{c:cc}));return true}need.push({c:cc,n:nn,k:kk})}
    busy();var mids={},made={},codes=[];CREW_IDS.forEach(function(c){if(D.mistrs[c]&&D.mistrs[c]!=="__new")mids[c]=D.mistrs[c]});
    var chain=Promise.resolve();
    need.forEach(function(x){chain=chain.then(function(){var key=x.n.toLowerCase()+"|"+x.k.toLowerCase();if(made[key]){mids[x.c]=made[key];return}
      var em=x.k.indexOf("@")>=0?x.k:"",ph=em?"":x.k;
      return callAdmin({action:"create",role:"mistr",name:x.n,email:em,phone:ph}).then(function(r){made[key]=r.id;mids[x.c]=r.id;codes.push({name:x.n,email:r.email||"",phone:ph,code:r.code,what:T("role_mistr")})})})});
    chain.then(function(){return callAdmin({action:"create_usek",name:D.name,partaky:[],mistrs:mids})}).then(function(){
      NEWCODES=codes.concat(NEWCODES);HUBNEW={name:"",mistrs:{A:"",B:"",C:""},nm:{}};toast(T("hub_created"));loadHub();if(codes.length)window.scrollTo(0,0)
    },function(e){if(codes.length){NEWCODES=codes.concat(NEWCODES);CREW_IDS.forEach(function(c){if(D.mistrs[c]==="__new"&&mids[c])D.mistrs[c]=mids[c]});loadHub()}
      toast(T("err_"+e.message)!=="err_"+e.message?T("err_"+e.message):e.message);t.disabled=false});return true}
  if(GROLE!=="admin")return false;
  var mid=t.getAttribute("data-v"),mm=mid&&MISTRI&&find(MISTRI,mid);
  if(act==="madd"){var n=$("#mName").value.trim(),em=$("#mEmail").value.trim(),ph=$("#mPhone").value.trim();if(!n||(em.indexOf("@")<0&&ph.replace(/\D/g,"").length<9)){toast(T("u_fill"));return true}
    busy();callAdmin({action:"create",role:"mistr",name:n,email:em,phone:ph}).then(function(r){NEWCODE={name:n,email:r.email||"",phone:ph,code:r.code};loadHub();window.scrollTo(0,0)},fail);return true}
  if(act==="mreset"&&mm){if(!confirm2("mr"+mm.id,t,T("u_reset_q")))return true;pendingDel=null;callAdmin({action:"reset",id:mm.id}).then(function(r){NEWCODE={name:mm.name,email:/@example\.com$/.test(mm.email)?"":mm.email,phone:mm.phone,code:r.code};render();window.scrollTo(0,0)},fail);return true}
  if(act==="mdel"&&mm){if(!confirm2("md"+mm.id,t,T("del_q")))return true;pendingDel=null;callAdmin({action:"delete",id:mm.id}).then(function(){toast(T("t_removed"));loadHub()},fail);return true}
  return false;
}
function doLogout(){
  try{localStorage.removeItem(LS_CACHE+USEK);localStorage.removeItem(LS_LAST)}catch(e){}
  (sb?sb.auth.signOut():Promise.resolve()).then(function(){location.hash="";location.reload()});
}
var chans=[];
function subscribe(){
  chans.forEach(function(c){sb.removeChannel(c)});chans=[];
  chans.push(sb.channel("ver-"+USEK).on("postgres_changes",{event:"*",schema:"public",table:"usek_ver",filter:"usek_id=eq."+USEK},function(p){
    if(p.new&&p.new.version>VER)loadState();
  }).subscribe());
  chans.push(sb.channel("msg-"+USEK).on("postgres_changes",{event:"*",schema:"public",table:"messages",filter:"usek_id=eq."+USEK},function(p){
    if(p.eventType==="INSERT"&&canEdit()&&p.new)toast("⚠ "+(p.new.from_name||"")+": "+p.new.text);
    loadMsgs();
  }).subscribe());
}

/* messages + calls */
function loadMsgs(){if(!sb||!USEK)return;sb.from("messages").select("*").eq("usek_id",USEK).eq("crew",CREW).order("created_at",{ascending:false}).limit(100).then(function(r){if(!r.error){MSGS=r.data||[];if(boot==="ready")render()}})}
function loadContacts(){if(!USEK)return;sb.rpc("usek_contacts",{u:USEK,c:CREW}).then(function(r){if(!r.error){CONTACTS=r.data||[];if(boot==="ready")render()}})}
function hmDate(ts){var d=new Date(ts);return String(d.getDate()).padStart(2,"0")+"."+String(d.getMonth()+1).padStart(2,"0")+" "+d.getHours()+":"+String(d.getMinutes()).padStart(2,"0")}
function curHourIdx(d){if(!S.startTime||!d||d.date!==iso(new Date()))return -1;var p=S.startTime.split(":"),st=(+p[0])*60+(+p[1]||0),now=new Date(),mm=now.getHours()*60+now.getMinutes();var h=Math.floor((mm-st)/60);return h>=0&&h<d.hours?h:-1}
function myPosNow(){
  var d=currentDay();if(!d||!PROFILE.person_id)return "";
  var h=curHourIdx(d);if(h<0)h=0;var dh=dayHour(d,h);
  for(var k in dh.by)if(dh.by[k]===PROFILE.person_id){var p=pos(k);return p?p.id:""}
  return "";
}
function telHref(p){return "tel:"+String(p||"").replace(/[^\d+]/g,"")}
function viewCalls(){
  var list=CONTACTS.filter(function(c){return c.name!==PROFILE.name});
  if(!list.length)return '<div class="card"><h2>📞 '+T("call_title")+'</h2><p class="mute">'+T("call_none")+'</p></div>';
  return '<div class="card"><h2>📞 '+T("call_title")+'</h2><div class="calls">'+list.map(function(c){
    return '<a class="callbtn" href="'+telHref(c.phone)+'"><b>'+esc(c.name)+'</b><span>'+roleName(c.role)+' · '+esc(c.phone)+'</span></a>'}).join("")+'</div></div>';
}
function pushOk(){return "serviceWorker" in navigator&&"PushManager" in window&&"Notification" in window&&!!CFG.VAPID_PUBLIC_KEY}
function viewPushCard(){
  if(!pushOk())return canEdit()?'<div class="card mute">'+T("push_unsupported")+'</div>':'';
  if(Notification.permission==="granted")return "";
  return '<div class="card row"><span class="sp">🔔 '+T(canEdit()?"push_q_boss":"push_q_op")+'</span><button class="pri" data-act="push">'+T("push_on")+'</button></div>';
}
function viewMsgs(){
  var h=viewPushCard();
  if(!canEdit()){
    var d=currentDay(),opts=[];
    if(d)S.loops.forEach(function(l){loopModel(d,l).ps.forEach(function(p){opts.push(p)})});
    var mine=myPosNow();
    h+='<div class="card"><h2>⚠ '+T("msg_title")+'</h2><p class="mute" style="margin:0 0 8px">'+T("msg_hint")+'</p>'+
      '<label class="lbl">'+T("msg_pos")+'</label><select id="msgPos" style="max-width:none">'+opts.map(function(p){return '<option value="'+esc(p.name)+'" '+(p.id===mine?"selected":"")+'>'+esc(p.name)+'</option>'}).join("")+'<option value="">'+T("msg_other")+'</option></select>'+
      '<label class="lbl">'+T("msg_text")+'</label><textarea id="msgText" rows="3" placeholder="'+T("msg_ph")+'"></textarea>'+
      '<button class="pri" style="width:100%;margin-top:10px" data-act="sendmsg">'+T("msg_send")+'</button></div>';
  }
  h+=viewCalls();
  var list=MSGS.slice().sort(function(a,b){return (a.resolved_at?1:0)-(b.resolved_at?1:0)||(b.created_at<a.created_at?-1:1)});
  h+='<div class="card"><h2>'+T(canEdit()?"msg_list_boss":"msg_list_op")+'</h2>';
  if(!list.length)h+='<p class="mute">'+T("msg_empty")+'</p>';
  list.forEach(function(m){
    h+='<div class="msg'+(m.resolved_at?" done":"")+'"><div class="row"><b class="sp">'+(m.resolved_at?"✓ ":"⚠ ")+esc(m.from_name||"")+(m.pos?' · '+esc(m.pos):'')+'</b><span class="mute">'+hmDate(m.created_at)+'</span></div>'+
      '<div class="msgtext">'+esc(m.text)+'</div>'+
      (m.resolved_at?'<div class="mute">'+T("msg_resolved",{name:esc(m.resolved_by||""),t:hmDate(m.resolved_at)})+'</div>':(canEdit()?'<button class="sm pri" data-resolve="'+m.id+'">'+T("msg_resolve")+'</button>':'<div class="mute">'+T("msg_waiting")+'</div>'))+'</div>';
  });
  return h+'</div>';
}
function sendMsg(){
  var txt=($("#msgText").value||"").trim(),ps=$("#msgPos").value;
  if(!txt){toast(T("msg_empty_text"));return}
  sb.from("messages").insert({usek_id:USEK,crew:CREW,from_name:PROFILE.name,pos:ps,text:txt}).select().single().then(function(r){
    if(r.error){toast(T("msg_fail"));return}
    toast(T("msg_sent"));
    sb.functions.invoke("notify",{body:{message_id:r.data.id}}).catch(function(){});
    loadMsgs();
  });
}
function resolveMsg(id){
  sb.from("messages").update({resolved_at:new Date().toISOString(),resolved_by:PROFILE.name}).eq("id",id).then(function(r){
    if(r.error){toast(T("msg_fail"));return}
    sb.functions.invoke("notify",{body:{message_id:id,resolved:true}}).catch(function(){});
    loadMsgs();
  });
}
function b64u(s){var p="=".repeat((4-s.length%4)%4),b=atob((s+p).replace(/-/g,"+").replace(/_/g,"/")),a=new Uint8Array(b.length);for(var i=0;i<b.length;i++)a[i]=b.charCodeAt(i);return a}
function savePushSub(sub){var j=sub.toJSON();return sb.from("push_subs").upsert({endpoint:j.endpoint,sub:j},{onConflict:"endpoint"})}
function enablePush(){
  if(!pushOk()){toast(T("push_unsupported"));return}
  Notification.requestPermission().then(function(p){
    if(p!=="granted"){toast(T("push_denied"));return}
    return navigator.serviceWorker.ready.then(function(reg){
      return reg.pushManager.getSubscription().then(function(s){return s||reg.pushManager.subscribe({userVisibleOnly:true,applicationServerKey:b64u(CFG.VAPID_PUBLIC_KEY)})});
    }).then(savePushSub).then(function(r){toast(r&&r.error?T("push_fail"):T("push_ok"));render()});
  }).catch(function(){toast(T("push_fail"))});
}
function refreshPush(){
  if(!pushOk()||Notification.permission!=="granted")return;
  navigator.serviceWorker.ready.then(function(reg){return reg.pushManager.getSubscription()}).then(function(s){if(s)savePushSub(s)}).catch(function(){});
}

/* users (mistr) */
function callAdmin(body){
  var to=new Promise(function(_,rej){setTimeout(function(){rej(new Error("fn_timeout"))},30000)});
  var call=sb.functions.invoke("admin-users",{body:body}).then(function(r){
    if(r.error){
      var ctx=r.error.context,st=ctx&&ctx.status?ctx.status:0;
      function bad(msg){var e=new Error(msg);e.status=st;throw e}
      if(ctx&&ctx.text)return ctx.text().then(function(tx){var j=null;try{j=JSON.parse(tx)}catch(x){}bad((j&&(j.error||j.message||j.msg))||tx||r.error.message)},function(){bad(r.error.message)});
      bad(r.error.message);
    }
    return r.data;
  });
  return Promise.race([call,to]).catch(function(e){var m=String((e&&e.message)||e||""),st=(e&&e.status)||0;
    if(st===404||/fn_timeout|Failed to send|Failed to fetch|NetworkError|Load failed/i.test(m))m=T("err_fn_missing")+" ("+(st?"HTTP "+st+": ":"")+m+")";
    else if(st===401||/not_logged_in|Invalid JWT/i.test(m))m=T("err_fn_auth")+" ("+m+")";
    else if(T("err_"+m)!=="err_"+m)m=T("err_"+m);
    else if(st>=500||!st)m=T("err_fn_server")+": "+m+(st?" (HTTP "+st+")":"");
    HUBERR=m;try{render()}catch(x){}throw new Error(m)});
}
var CTS=null;
function loadCts(){sb.from("contacts").select("*").eq("usek_id",USEK).order("role",{ascending:false}).order("name").then(function(r){CTS=r.error?[]:(r.data||[]);render()})}
function viewCts(){
  if(CTS===null){loadCts();return ""}
  var h='<div class="card"><h2>📞 '+T("ct_title")+'</h2><p class="mute" style="margin:0 0 8px">'+T("ct_hint")+'</p>';
  CTS.forEach(function(c){h+='<div class="mrow"><span class="sp"><b>'+esc(c.name)+'</b> <span class="rolechip r-'+c.role+'">'+roleName(c.role)+'</span><br><span class="mute">'+esc(c.phone)+'</span></span><button class="sm danger" data-ctdel="'+c.id+'">✕</button></div>'});
  h+='<div class="row" style="margin-top:8px"><input type="text" id="ctName" placeholder="'+T("name")+'" style="flex:1;min-width:110px"><input type="tel" id="ctPhone" placeholder="+420 …" style="flex:1;min-width:120px"><select id="ctRole" style="max-width:110px"><option value="partak">'+roleName("partak")+'</option><option value="mistr">'+roleName("mistr")+'</option></select><button class="pri sm" data-act="ctadd">'+T("add")+'</button></div></div>';
  return h;
}
function loadUsers(){callAdmin({action:"list",usek_id:USEK,crew:CREW}).then(function(d){USERS=d.users||[];render()},function(e){USERS=[];toast(e.message);render()})}
function appUrl(){return location.origin+location.pathname}
function viewUsers(){
  if(USERS===null){loadUsers();return '<div class="card mute">'+T("loading")+'</div>'}
  var h='';
  if(NEWCODE)h+=viewNewCode();
  h+='<div class="card"><h2>'+T("u_add")+'</h2>'+
    '<div class="row"><input type="text" id="uName" placeholder="'+T("name")+'" style="flex:1;min-width:130px"><select id="uRole" style="max-width:150px"><option value="operator">'+roleName("operator")+'</option><option value="partak">'+roleName("partak")+'</option></select></div>'+
    '<div class="row" style="margin-top:6px"><input type="email" id="uEmail" placeholder="E-mail" style="flex:1;min-width:150px"><input type="tel" id="uPhone" placeholder="'+T("phone")+'" style="flex:1;min-width:130px"></div>'+
    '<div class="row" style="margin-top:6px"><span class="mute">'+T("u_link")+'</span><select id="uPerson" style="flex:1;max-width:none"><option value="">—</option>'+S.people.map(function(p){return '<option value="'+p.id+'">'+esc(p.name)+'</option>'}).join("")+'</select></div>'+
    '<button class="pri" style="width:100%;margin-top:10px" data-act="ucreate">'+T("u_create")+'</button><p class="mute" style="margin:8px 0 0">'+T("u_hint")+'</p></div>';
  h+=viewCts();
  h+='<div class="card"><h2>'+T("u_list",{n:USERS.length})+'</h2>';
  USERS.forEach(function(u){
    var me=u.id===PROFILE.id;
    h+='<div class="person"><div class="row"><b class="sp">'+esc(u.name)+(me?' <span class="mute">('+T("u_you")+')</span>':'')+'</b><span class="rolechip r-'+u.role+'">'+roleName(u.role)+'</span></div>'+
      '<div class="mute">'+esc(/@example\.com$/.test(u.email)?"":u.email)+(u.phone?' · '+esc(u.phone):'')+(u.person_id&&person(u.person_id)?' · ↔ '+esc(person(u.person_id).name):'')+'</div>'+
      '<div class="row" style="margin-top:6px"><input type="tel" value="'+esc(u.phone||"")+'" data-uphone="'+u.id+'" placeholder="'+T("phone")+'" style="flex:1;min-width:120px">'+
      (me?'':'<select data-urole="'+u.id+'" style="max-width:130px">'+["operator","partak"].map(function(r){return '<option value="'+r+'" '+(u.role===r?"selected":"")+'>'+roleName(r)+'</option>'}).join("")+'</select>')+
      '<select data-uperson="'+u.id+'" style="max-width:130px"><option value="">↔ —</option>'+S.people.map(function(p){return '<option value="'+p.id+'" '+(u.person_id===p.id?"selected":"")+'>↔ '+esc(p.name)+'</option>'}).join("")+'</select></div>'+
      '<div class="row" style="margin-top:6px"><button class="sm" data-ureset="'+u.id+'">🔑 '+T("u_reset")+'</button>'+(me?'':'<button class="sm danger" data-udel="'+u.id+'">✕ '+T("u_del")+'</button>')+'</div></div>';
  });
  return h+'</div>';
}

/* journal (mistr) */
function loadAudit(){sb.from("audit").select("*").eq("usek_id",USEK).or("crew.eq."+CREW+",crew.is.null").order("at",{ascending:false}).limit(500).then(function(r){AUDIT=r.error?[]:(r.data||[]);render()})}
function viewJournal(){
  if(AUDIT===null){loadAudit();return '<div class="card mute">'+T("loading")+'</div>'}
  var who={};AUDIT.forEach(function(a){who[a.user_name||"?"]=1});
  var list=AUDIT.filter(function(a){return (!jFilter.who||a.user_name===jFilter.who)&&(!jFilter.day||(a.at||"").slice(0,10)===jFilter.day||a.day===jFilter.day)});
  var h='<div class="card"><h2>📋 '+T("j_title")+'</h2><p class="mute" style="margin:0 0 8px">'+T("j_hint")+'</p><div class="row"><input type="date" id="jDay" value="'+esc(jFilter.day)+'"><select id="jWho" style="flex:1;max-width:none"><option value="">'+T("j_all")+'</option>'+
    Object.keys(who).map(function(n){return '<option '+(jFilter.who===n?"selected":"")+'>'+esc(n)+'</option>'}).join("")+'</select><button class="sm" data-act="jreload">↻</button></div></div><div class="card">';
  if(!list.length)h+='<p class="mute">'+T("j_empty")+'</p>';
  list.forEach(function(a){
    h+='<div class="jrow"><div class="row"><b>'+esc(a.user_name||"?")+'</b><span class="rolechip r-'+esc(a.role||"")+'">'+(a.role?roleName(a.role):"")+'</span><span class="sp"></span><span class="mute">'+hmDate(a.at)+'</span></div>'+
      '<div>'+esc(a.summary||"")+'</div>'+(a.day?'<div class="mute">'+T("j_shift")+': '+esc(/^\d{4}-\d\d-\d\d$/.test(a.day)?fmtShort(a.day):a.day)+'</div>':'')+'</div>';
  });
  return h+'</div>';
}
function myCard(d){
  if(!PROFILE.person_id||!person(PROFILE.person_id))return "";
  var pid=PROFILE.person_id,now=curHourIdx(d),rows=[];
  var mid=trainOf(d,pid);
  for(var h=0;h<d.hours;h++){var dh=dayHour(d,h),where=T("free_w"),who2=mid||pid;for(var k in dh.by)if(dh.by[k]===who2)where=pos(k).name+(mid?" · 🎓 "+T("with_x",{x:person(mid).name}):"");if(gone(d,pid,h))where="—";
    rows.push('<div class="myrow'+(h===now?" now":"")+'"><span>'+T("hour",{n:h+1})+'</span><b>'+esc(where)+'</b></div>')}
  if((d.absent||[]).indexOf(pid)>=0)rows=['<div class="mute">'+T("abs_s_abs")+'</div>'];
  return '<div class="card"><h2>👤 '+T("my_day",{name:esc(person(pid).name)})+'</h2>'+rows.join("")+'</div>';
}

window.addEventListener("hashchange",function(){sheet=null;if(tab()==="journal")AUDIT=null;if(tab()==="users"){USERS=null;CTS=null}render()});
function start(){
  if(!CFG.SUPABASE_URL||!CFG.SUPABASE_ANON_KEY||!window.supabase){boot="noconfig";render();return}
  sb=window.supabase.createClient(CFG.SUPABASE_URL,CFG.SUPABASE_ANON_KEY,{auth:{persistSession:true,autoRefreshToken:true}});
  sb.auth.getSession().then(function(r){if(r.data&&r.data.session)afterLogin();else{boot="login";render()}},function(){boot="login";render()});
}
render();start();
})();
