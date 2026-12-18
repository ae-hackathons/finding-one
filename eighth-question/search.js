// A suffix test is truthful exactly when the maximum (0 for empty) is in it.
const memo = new Map()
function build(live,d) {
  const key=d+'|'+live.map(([i,b])=>i+':'+b).join(',')
  if (memo.has(key)) return memo.get(key)
  if (live.length<=1) return {answer:live[0]?.[0]??0}
  if (!d || live.reduce((s,[,b])=>s+(b===2?d+1:1),0)>2**d) return null
  const cuts=live.slice(1).map(([i])=>i).sort((a,b)=>Math.abs(a-8)-Math.abs(b-8))
  for (const cut of cuts) {
    const branch=y=>build(live.map(([i,b])=>[i,b-Number((i>=cut)!==y)]).filter(([,b])=>b),d-1)
    const yes=branch(true)
    if (!yes) continue
    const no=branch(false)
    if (no) {
      const result={cut,yes,no}
      memo.set(key,result)
      return result
    }
  }
  memo.set(key,null)
  return null
}
const root=build(Array.from({length:16},(_,i)=>[i,2]),8)
function run(mask,lie=0) {
  let t=root, steps=[]
  while(t.cut) {
    const truth=Boolean(mask>>(t.cut-1)), flip=steps.length+1===lie
    const reply=truth!==flip
    steps.push([t.cut===15?'15':t.cut+'–15',reply,flip])
    t=reply?t.yes:t.no
  }
  return {result:t.answer?[t.answer]:[],steps}
}
if(typeof module!=='undefined') module.exports=run
