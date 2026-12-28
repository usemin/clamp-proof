def clamp (lo hi x : Int) : Int :=
  if x < lo then lo
  else if x > hi then hi
  else x

theorem clamp_lower (lo hi x : Int) (h : lo <= hi) : lo <= clamp lo hi x := by
  unfold clamp  
  split <;> omega

theorem clamp_higher (lo hi x : Int) (h : lo <= hi) : hi >= clamp lo hi x := by
  unfold clamp  
  split <;> omega
