import Minimum
open Many Profiles
#eval do
  for d in [0:3] do
    for s in [1:5] do
      IO.println s!"truth {d} {s} {capacity s d}"
  for d in [0:3] do
    for fixed in [false,true] do
      for s in [1:4] do
        for t in [0:2] do
          IO.println s!"general {d} {fixed} {s} {t} {cap fixed (2^d) s t d}"
