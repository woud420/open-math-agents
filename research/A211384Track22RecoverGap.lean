import A211384Track22RecoverIdent
import A211384Track22FiniteOrbitSpanMust
import A211384Track22FiniteHalfSum

/-!
# Quantitative growth between any two indices below the first quotient loss
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem third_record : 3^16 ≤ Q 3 980 := by
  apply Nat.le_of_mul_le_mul_right _ (positive (by decide : 0 < 980))
  rw [quot,show 3*980=2940 by decide,
    ←table_sound 980 (by decide) (by decide),
    ←table_sound 2940 (by decide) (by decide)]
  decide +kernel

theorem gap_next (h : Prior n) (hx : 0 < x) (hy : 3*x+2940 ≤ y)
    (hn : y < n) :
    ∃ z, x < z ∧ z ≤ y ∧ z+1470 ≤ 3*(x+1470) ∧ 3^16*a x ≤ a z := by
  let u := (x+979)/980
  have hu : 0 < u := by unfold u;omega
  have ht : x ≤ u*980 ∧ u*980 ≤ x+979 := by unfold u;omega
  have he := h.scale threePrime (by decide : 1 < 980) hu (.inl (by decide)) (by omega)
  have hh := Nat.mul_le_mul (third_record.trans he) (term_mono ht.1)
  rw [quot] at hh
  exact ⟨_,by omega,by omega,by omega,hh⟩

theorem gap_estimate (h : Prior n) {x : ℕ} (hx : 0 < x) (hy : x ≤ y) (hn : y < n) :
    (y+1470)^16*a x ≤ (3*(x+1470))^16*a y := by
  by_cases he : 3*x+2940 ≤ y
  · obtain ⟨z,hz,ht,hs,hh⟩ := gap_next h hx he hn
    have hg := gap_estimate h (show 0 < z by omega) ht hn
    rw [Nat.mul_pow,Nat.mul_assoc (3^16)] at hg
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3^16)
    rw [Nat.mul_left_comm (3^16) ((y+1470)^16)]
    exact (Nat.mul_le_mul_left _ hh).trans (hg.trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs 16))))
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 16) (term_mono hy)
termination_by y-x
decreasing_by omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.third_record
#print axioms A211384Rounding.LastFall.gap_next
#print axioms A211384Rounding.LastFall.gap_estimate
