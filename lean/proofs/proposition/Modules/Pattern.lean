import Base

namespace PathDomatic

/-- The four offsets in Section 5 of Zixuan He's construction. -/
def radii (L d x : ℤ) : ℤ :=
  let t := x % (2 * L)
  if t = 0 then (if d = 0 then 1 else if d = 3 then L+1 else L)
  else if t = L then (if d ≤ 1 then 1 else L+d-1)
  else if t = 2 ∧ d = 1 then 3
  else if t = 2 ∧ d = 3 then L
  else if t = 8 ∧ d = 3 then 9
  else f0 L x

structure Good (L d : ℤ) : Prop where
  size : 5 ≤ L
  odd : L % 2 = 1
  three : L % 3 ≠ 0
  lo : 0 ≤ d
  hi : d ≤ 3
  one : d = 1 → 11 ≤ L
  last : d = 3 → 25 ≤ L

end PathDomatic
