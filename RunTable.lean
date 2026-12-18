import Table
open Hunt
#eval do
  for d in [0:13] do
    let n := 2^d / (d+1)
    let f := table n d
    let ok := (List.range (n+1)).filter fun a => f 2 a > 0
    if ok != List.range ok.length then throw (IO.userError "hole")
    IO.println s!"{d} {ok.length - 1}"
