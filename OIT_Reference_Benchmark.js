// OIT revision V. Run: node OIT_Reference_Benchmark.js
// Dependency-free deterministic comparison. See report limitations.
// Aquinas ST I q.11 a.3 and Hegel Encyclopedia Logic §156 proxies:
// OIT_Comparative_Methodology_Manuscript_v2.md, sections 6.1–6.2.

function runBenchmark() {
  // Finite semantic proxies from OIT manuscript v2, sections 6.1 and 6.2.
  // All models in the specified bounded proxies are enumerated.
  // These are not all models of the historical arguments.
  const cases = [
    {name:"Aquinas: perfection and uniqueness", worlds:[1,2,3],
      target:w=>w!==3,
      criteria:[{id:"base",mask:0,accept:w=>true},
        {id:"separation",mask:1,accept:w=>w!==3}], observations:1},
    {name:"Hegel: reciprocity and mediation",worlds:[0,1,2,3],
      target:w=>w===3,
      criteria:[{id:"base",mask:0,accept:w=>true},
        {id:"left",mask:1,accept:w=>(w&1)!==0},
        {id:"right",mask:2,accept:w=>(w&2)!==0},
        {id:"both",mask:3,accept:w=>w===3}],observations:2}
  ];
  // Optional external-comparator control: all three local verdicts.
  if(process.argv.includes('--external')) cases.push({name:'Symmetric three-criterion control',worlds:[0,1],target:w=>w===1,criteria:[{id:'weak',mask:0,accept:w=>true},{id:'positive',mask:1,accept:w=>w===1},{id:'negative',mask:2,accept:w=>w===0}],observations:2});
  const classify = (hasPositive,hasNegative) =>
    hasPositive ? (hasNegative?"open":"positive") : (hasNegative?"negative":"dead");
  function summarize(verdicts) {
    const v=Object.values(verdicts);
    return {possiblePositive:v.includes("positive"),possibleNegative:v.includes("negative"),
      robustPositive:v.length>0&&v.every(x=>x==="positive"),
      robustNegative:v.length>0&&v.every(x=>x==="negative")};
  }
  function direct(input) {
    return Object.fromEntries(input.criteria.map(c=>[c.id,
      classify(input.worlds.some(w=>c.accept(w)&&input.target(w)),
      input.worlds.some(w=>c.accept(w)&&!input.target(w)))]));
  }
  // OIT: evaluate each criterion's evidence-equivalence cell directly.
  function oit(input,active) {
    return Object.fromEntries(input.criteria.map(c=>{
      const cell=input.worlds.filter(w=>input.criteria.some(d=>
        ((c.mask^d.mask)&active)===0&&d.accept(w)));
      return [c.id,classify(cell.some(input.target),cell.some(w=>!input.target(w)))];
    }));
  }
  // Pawlak reference implementation: explicitly form the universe of
  // admitted criterion/model pairs, partition it, and compute lower/upper
  // approximations. Does not call the OIT or direct evaluator.
  function rough(input,active) {
    const blocks=new Map(), points=[];
    for(const c of input.criteria) for(const w of input.worlds) if(c.accept(w)){
      const u={criterion:c.id, key:c.mask&active, satisfies:input.target(w)};
      points.push(u);
      if(!blocks.has(u.key))blocks.set(u.key,[]);
      blocks.get(u.key).push(u);
    }
    const lower=new Set(), upper=new Set(), negativeLower=new Set();
    for(const block of blocks.values()){
      if(block.every(u=>u.satisfies)) for(const u of block)lower.add(u);
      if(block.some(u=>u.satisfies)) for(const u of block)upper.add(u);
      if(block.every(u=>!u.satisfies)) for(const u of block)negativeLower.add(u);
    }
    return Object.fromEntries(input.criteria.map(c=>{
      const u=points.find(p=>p.criterion===c.id);
      if(!u) throw new Error("dead criterion: excluded by benchmark admission contract");
      return [c.id,lower.has(u)?"positive":negativeLower.has(u)?"negative":upper.has(u)?"open":"invalid"];
    }));
  }
  function equal(a,b,msg) {
    if(JSON.stringify(a)!==JSON.stringify(b))throw new Error(msg);
  }
  const results=[];
  for(const input of cases){
    const d=direct(input);
    const s=summarize(d);
    for(let active=0;active<(1<<input.observations);active++){
      const o=oit(input,active),r=rough(input,active);
      equal(o,r,input.name+" OIT/rough mismatch");
      equal(summarize(o).robustPositive,s.robustPositive,"robust positive mismatch");
      equal(summarize(o).robustNegative,s.robustNegative,"robust negative mismatch");
      if(active===(1<<input.observations)-1)equal(o,d,"fine partition mismatch");
      const rows=input.criteria.flatMap(c=>input.worlds.filter(w=>c.accept(w)).map(w=>({criterion:c.id,world:w,mask:c.mask,truth:input.target(w)})));
      results.push({case:input.name,activeMask:active,observations:input.observations,rows,direct:d,oit:o,rough:r,
        directSummary:s,oitSummary:summarize(o)});
    }
  }
  if(!results.some(r=>r.directSummary.possiblePositive!==r.oitSummary.possiblePositive))
    throw new Error("missing information-loss example");
  const empty={criteria:[],worlds:[],target:()=>true};
  equal(oit(empty,0),rough(empty,0),"empty mismatch");
  equal(summarize(oit(empty,0)),{possiblePositive:false,possibleNegative:false,
    robustPositive:false,robustNegative:false},"empty vacuity");
  return {protocol:"OIT revision V / bounded reference comparison",comparisons:results.length,
    localVerdictsCompared:results.reduce((n,r)=>n+Object.keys(r.oit).length,0),
    allChecksPassed:true,emptyAdmissionGuard:true,results,
    limitations:["Finite proxies, not historical validity or exhaustive first-order semantics.",
      "Reference implementations written for this benchmark; not independently published implementations.",
      "Evidence masks disclose bridge membership; no independent epistemic warrant is claimed.",
      "No speed, novelty, or practical superiority claim."]};
}

console.log(JSON.stringify(runBenchmark(), null, 2));
