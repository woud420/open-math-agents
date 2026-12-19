import A211384Track22Ridge

/-!
# Using the gcd and a second endpoint to handle one small rounded quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def Test.guard (r : Test) (c : Nat) :=
  (r.kp*c≤r.xp ∨ ¬r.gcd∣r.kp ∨ r.top*(r.kp*(2*r.xq))<r.left) ∧
  (r.kq*c≤r.xq ∨ ¬r.gcd∣r.kq ∨ r.top*(2*r.xp*r.kq)<r.left)

theorem ridge_side {g : Nat} (hl : side x k g t≤k) :
    side x k g t=0 ∨ g∣k := by
  have hh : Nat.lcm g k∣side x k g t := Nat.dvd_mul_left ..
  by_cases he : side x k g t=0
  · exact .inl he
  have hp := Nat.le_of_dvd (by omega : 0<side x k g t) (Nat.dvd_trans (Nat.dvd_lcm_right ..) hh)
  exact .inr (by rw [show k=side x k g t by omega];exact Nat.dvd_trans (Nat.dvd_lcm_left ..) hh)

theorem ridge_cost {g l u v : Nat}
    (hd : t*((x+k*c)*(y+d*c))<l*c)
    (hl : k*c≤x ∨ ¬g∣k ∨ t*(k*(2*y))<l)
    (hh : u≤k) (hi : u=0 ∨ g∣k)
    (hv : v≤2*y) (hf : l≤t*(u*v)) : False := by
  have hh' := Nat.le_trans hf (Nat.mul_le_mul_left _ (Nat.mul_le_mul hh hv))
  rcases hl with he|he|he
  · have hb := Nat.mul_le_mul_right c hh'
    rw [show t*(k*(2*y))*c=t*((2*(k*c))*y) by ac_rfl] at hb
    exact Nat.not_le_of_lt hd (Nat.le_trans hb
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))))
  · rw [hi.resolve_right he,Nat.zero_mul,Nat.mul_zero] at hf
    rw [show l=0 by omega,Nat.zero_mul] at hd
    omega
  exact Nat.not_le_of_lt he hh'

theorem Test.divided_both {r : Test} (hd : r.divided b c)
    (hg : r.guard c) (hb : 0<b) (ht : b≤t) (hf : r.fits t) (hv : r.value≤t) :
    r.kp*t>r.xp ∧ r.kq*t>r.xq := by
  have hu := scaled_upper t r.xp r.kp r.gcd
  have hw := scaled_upper t r.xq r.kq r.gcd
  have aux {x k g : Nat} (he : x<k*t) : side x k g t≤k := by
    unfold side roundTo
    rw [Nat.div_eq_of_lt he,Nat.zero_add,Nat.one_mul]
    exact Nat.div_mul_le_self ..
  rcases Nat.lt_or_ge r.xp (r.kp*t) with hp|hp <;>
    rcases Nat.lt_or_ge r.xq (r.kq*t) with hq|hq
  · exact ⟨hp,hq⟩
  · have hs : r.second t*r.value≤2*r.xq :=
      Nat.le_trans (Nat.mul_le_mul_left _ hv) (Nat.le_trans hw (by omega))
    unfold Test.fits at hf
    rw [Nat.mul_assoc _ _ r.value] at hf
    exact False.elim (ridge_cost hd.2.2 hg.1 (aux hp) (ridge_side (aux hp)) hs hf)
  · have hs : r.first t*r.value≤2*r.xp :=
      Nat.le_trans (Nat.mul_le_mul_left _ hv) (Nat.le_trans hu (by omega))
    unfold Test.fits at hf
    rw [Nat.mul_comm (side ..),Nat.mul_assoc _ _ r.value] at hf
    have hl := hd.2.2
    unfold Test.cost envelope at hl
    rw [Nat.mul_comm (_+_)] at hl
    have hw' := hg.2
    rw [Nat.mul_comm (2*r.xp)] at hw'
    exact False.elim (ridge_cost hl hw' (aux hq) (ridge_side (aux hq)) hs hf)
  exact False.elim (Test.divided_fall hd hb ht hf hv hp hq)

end A211384Rounding
#print axioms A211384Rounding.ridge_side
#print axioms A211384Rounding.ridge_cost
#print axioms A211384Rounding.Test.divided_both
