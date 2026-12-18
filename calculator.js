function minimum(n){
 let prev=[0,1,2].map(z=>Array.from({length:n+1},(_,a)=>Math.max(0,2-a-Number(z>0))))
 for(let d=0;!prev[2][n];d++){
  const H=2**d
  prev=[0,1,2].map(z=>Array.from({length:n+1},(_,a)=>{
   const limit=2*H+1-(d+2)*a-[0,1,d+2][z]
   let best=0
   for(let i=0;limit>0&&i<=a;i++){
    const x=a-i,y=prev[Math.max(z-1,0)][i]
    if(y<=x)continue
    const r=Math.min(prev[z][x],H+1-(d+1)*x-[0,1,d+1][z]-i)
    if(r>0)best=Math.max(best,r+(x===0?y-1:0))
   }
   return Math.max(0,Math.min(best,limit))
  }))
  if(prev[2][n])return d+1
 }
 return 0
}
if(typeof module!=='undefined')module.exports=minimum
