import A211384Track22FiniteOrbitCenterGcd

/-!
# A slot estimate unless two earlier multipliers share a large prime power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OrbitClash (p q z r b : Nat) :=
  ∃ t, IsPrime t ∧ MirrorClash (p*(q*(z/r))) (r*(q*(z/r))) b t

def OrbitRow (p z r : Nat) :=
  IsPrime r ∧ r∣z ∧ r<z ∧ r≠p ∧ ¬2∣r

theorem Peak.orbit_center_single (h : Peak p q z) (hr : OrbitRow p z r)
    (hm : ¬OrbitClash p q z r b) :
    slots p q z*Q r (z/r)<Q r (p*(z/r))*mirrorAllowance b (p*q*z) := by
  obtain ⟨hr,⟨x,rfl⟩,hl,hn,_⟩ := hr
  have hz := h.base
  have hp := h.pair.left
  have hq := h.pair.right.large
  have hv := hr.large
  have hx : 1<x := Nat.lt_of_mul_lt_mul_left (by rwa [Nat.mul_one] : r*1<r*x)
  have hy := Nat.mul_pos (by omega : 0<q) (by omega : 0<x)
  rw [Nat.mul_div_cancel_left _ (by omega : 0<r)]
  refine lt_of_lt_of_le (h.orbit_center_fee hv hx) (Nat.mul_le_mul_left _
    (Nat.le_of_dvd (origin_quad_positive b (p*q*(r*x))) ?_))
  apply orbit_center_gcd hp hr hn hy
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (lt_index hv (by omega)).le)
  · rw [Nat.mul_left_comm r q,Nat.mul_assoc p]
    exact Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt hp.large)
  intro t ht hu
  apply hm
  rw [OrbitClash,Nat.mul_div_cancel_left _ (by omega : 0<r)]
  exact ⟨t,ht,hu⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_center_single
