import A211384Track22FiniteGreedyOriginEventual
import A211384Track22FiniteCornerRiseCore

/-!
# Remove the common small powers before comparing the prime deletion rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def originFoot (p q z i : Nat) :=
  if p=q then cornerRaw p q z i i else cornerRaw p q z i z

def originFloor (p q z d : Nat) (l : Finset Nat) :=
  l.lcm (fun i=>residual (originFoot p q z i) d)

def originTop (p q z i : Nat) := if p=q then 1 else Q (z/i) (q*i)

theorem origin_foot_pos (hp : 0<p) (hq : 0<q) (hz : 0<z) (hi : 0< i) :
    0<originFoot p q z i := by
  unfold originFoot
  split
  · exact Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.mul_pos
      (positive (Nat.mul_pos hp hi)) (positive (Nat.mul_pos hq hi)))
  exact Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.mul_pos
    (positive (Nat.mul_pos hp hi)) (positive (Nat.mul_pos hq hz)))

theorem origin_floor_pos (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hl : ∀ i∈l,0< i) : 0<originFloor p q z d l := by
  refine Nat.pos_of_dvd_of_pos (Finset.lcm_dvd
    (fun i hi=>Finset.dvd_prod_of_mem _ hi)) (Finset.prod_pos ?_)
  exact fun i hi=>Nat.pos_of_dvd_of_pos (residual_dvd ..) (origin_foot_pos hp hq hz (hl i hi))

theorem origin_foot_top (hp : 0<p) (hq : 0<q) (hi : CornerIndex z i) :
    originFoot p q z i∣originTop p q z i*lossDiv p q i := by
  unfold originFoot originTop
  split
  · rw [Nat.one_mul]
    exact corner_earlier hp hq hi.1 hi.1 hi.1 hi.2.1 hi.2.2 (Nat.dvd_refl _) (Nat.dvd_refl _)
  have hz := Nat.lt_trans hi.1 hi.2.1
  have h₁ := (residual_spec (Nat.mul_pos (positive (Nat.mul_pos hp hi.1))
    (positive (Nat.mul_pos hq hi.1)))).mp (show cornerRaw p q z i i∣lossDiv p q i from
      corner_earlier hp hq hi.1 hi.1 hi.1 hi.2.1 hi.2.2 (Nat.dvd_refl _) (Nat.dvd_refl _))
  apply (residual_spec (Nat.mul_pos (positive (Nat.mul_pos hp hi.1))
    (positive (Nat.mul_pos hq hz)))).mpr
  rw [Nat.mul_assoc (Q ..)]
  have he := Nat.mul_dvd_mul_left (Q (z/i) (q*i)) h₁
  rwa [Nat.mul_left_comm (Q ..),quot,Nat.mul_left_comm (z/i),Nat.div_mul_cancel hi.2.2] at he

end A211384Rounding
#print axioms A211384Rounding.origin_foot_pos
#print axioms A211384Rounding.origin_floor_pos
#print axioms A211384Rounding.origin_foot_top
