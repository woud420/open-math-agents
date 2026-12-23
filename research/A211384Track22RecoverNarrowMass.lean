import A211384Track22RecoverNarrowSum

/-!
# The combined drop at a first loss forces a large total at simultaneous decreases
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem pair_packed (hl : 2*t ≤ 3*x) (hu : 3*t ≤ y) :
    pairValue t * a (2*x) ≤ pairValue x * a y := by
  unfold pairValue
  rw [Nat.mul_comm _ (a (2*x)),Nat.mul_assoc (a (2*x))]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (term_mono hl) (term_mono hu))

theorem FirstTilt.joint_bill (h : FirstTilt n z (2*z) y) (hy : 3*z < y)
    (ht : z ≤ t) (hl : 2*t ≤ 3*z) (hu : 3*t ≤ y)
    (hm : modulus y ≤ b*a q) :
    dropAt z y*a z*a t < b*a q*(a z + ∑ i ∈ Ioc z t, jointCharge i) := by
  have hz := h.base
  let S := a z + ∑ i ∈ Ioc z t, jointCharge i
  have he := Nat.mul_le_mul_right (a (2*z)) (joint_cost (by omega : 0 < z) ht)
  rw [Nat.mul_right_comm (pairValue t)] at he
  have hh := he.trans (Nat.mul_le_mul_right S (pair_packed hl hu))
  rw [Nat.mul_assoc,Nat.mul_assoc (pairValue z) (a y)] at hh
  have hv := Nat.le_of_mul_le_mul_left hh (pairValue_pos (by omega))
  have hg := (h.debit hy).2.trans_le (Nat.mul_le_mul_right _ hm)
  rw [Nat.mul_right_comm (dropAt z y)] at hg
  have hr := Nat.mul_lt_mul_of_pos_right hg
    (show 0 < S from lt_of_lt_of_le (positive (by omega)) (Nat.le_add_right ..))
  rw [Nat.mul_assoc (dropAt z y*a z),Nat.mul_right_comm (b*a q)] at hr
  have hx := (Nat.mul_le_mul_left _ hv).trans_lt hr
  rw [←Nat.mul_assoc] at hx
  exact Nat.lt_of_mul_lt_mul_right hx

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.pair_packed
#print axioms A211384Rounding.LastFall.FirstTilt.joint_bill
