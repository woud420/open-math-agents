import A211384Track22EdgeTriple

/-!
# An intermediate cutoff for two rounded quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def Test.first (r : Test) (b : Nat) := side r.xp r.kp r.gcd b
def Test.second (r : Test) (b : Nat) := side r.xq r.kq r.gcd b

theorem ridge_flat {f l U V : Nat} (hc : t≤c)
    (hu : U*c≤x+k*c) (hv : V*t≤y+d*t)
    (hh : l≤f*(U*V*t)) (hd : f*((x+k*c)*(y+d*c))<l*c) : False := by
  have hs := Nat.mul_le_mul hu (Nat.le_trans hv
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _))
  rw [Nat.mul_mul_mul_comm,Nat.mul_comm c,←Nat.mul_assoc] at hs
  have h := Nat.mul_le_mul_right c hh
  rw [Nat.mul_assoc f] at h
  exact Nat.not_le_of_lt hd (Nat.le_trans h (Nat.mul_le_mul_left _ hs))

def Test.flat (r : Test) (b c : Nat) :=
  r.first b*c≤r.xp+r.kp*c ∨ r.second b*c≤r.xq+r.kq*c

theorem Test.flat_below {r : Test} (hb : 0<b) (ht : b≤t) (hc : t≤c)
    (hu : r.flat b c) (hd : r.cost c<r.left*c)
    (hv : r.value≤t) : ¬r.fits t := by
  intro hf
  have hh := Nat.le_trans hf (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv))
  rcases hu with h|h
  · have hi := Nat.le_trans (Nat.mul_le_mul_right c
      (show r.first t≤r.first b from side_anti hb ht)) h
    exact ridge_flat hc hi (scaled_upper ..) hh hd
  have hi := Nat.le_trans (Nat.mul_le_mul_right c
    (show r.second t≤r.second b from side_anti hb ht)) h
  rw [Nat.mul_comm (side ..)] at hh
  unfold Test.cost envelope at hd
  rw [Nat.mul_comm (_+_)] at hd
  exact ridge_flat hc hi (scaled_upper ..) hh hd

/-- One or both of the exact rounded values handle the part
below c. Starting at c, use the continuous estimate. -/
def Test.divided (r : Test) (b c : Nat) :=
  b≤c ∧ (b=c ∨ r.flat b c ∨ r.top*(r.first b*r.second b*(c-1))<r.left) ∧
    r.cost c<r.left*c

theorem Test.divided_start {r : Test} (hd : r.divided b c)
    (hb : 0<b) (ht : b≤t) (hf : r.fits t) (hv : r.value≤t) : c≤t := by
  rcases hd.2.1 with he|he|he
  · omega
  · exact Nat.le_of_not_lt fun hh=>Test.flat_below hb ht (Nat.le_of_lt hh) he hd.2.2 hv hf
  apply Nat.le_of_not_lt
  intro h
  have hu : r.first t≤r.first b := side_anti hb ht
  have hw : r.second t≤r.second b := side_anti hb ht
  exact Nat.not_le_of_lt he (Nat.le_trans hf (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (Nat.mul_le_mul hu hw) (by omega))))

theorem Test.divided_fall {r : Test} (hd : r.divided b c)
    (hb : 0<b) (ht : b≤t) (hf : r.fits t) (hv : r.value≤t)
    (hu : r.kp*t≤r.xp) (hw : r.kq*t≤r.xq) : False := by
  have h := Test.divided_start hd hb ht hf hv
  have hk := Nat.mul_le_mul hu (Nat.le_trans (Nat.mul_le_mul_left _ h) hw)
  rw [Nat.mul_mul_mul_comm,←Nat.mul_assoc] at hk
  have he := Nat.mul_le_mul_left r.top (endpoint_lower h hk)
  rw [←Nat.mul_assoc,←Nat.mul_assoc r.top _ t] at he
  have hi := Nat.lt_of_le_of_lt he (Nat.mul_lt_mul_of_pos_right hd.2.2
    (Nat.lt_of_lt_of_le hb ht))
  rw [Nat.mul_right_comm r.left] at hi
  let s := {r with value:=t}
  have hf' : s.fits s.value := Nat.le_trans hf
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv))
  exact s.blocked (Nat.lt_of_mul_lt_mul_right hi) hf'


end A211384Rounding
#print axioms A211384Rounding.ridge_flat
#print axioms A211384Rounding.Test.flat_below
#print axioms A211384Rounding.Test.divided_start
#print axioms A211384Rounding.Test.divided_fall
