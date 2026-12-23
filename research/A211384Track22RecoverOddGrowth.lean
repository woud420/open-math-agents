import A211384Track22RecoverOddThreshold

/-!
# A nineteenth power bound using the doubling record at 1473
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem double_record : 2^19 ≤ Q 2 1473 := by
  apply Nat.le_of_mul_le_mul_right _ (positive (by decide : 0 < 1473))
  rw [quot,show 2*1473=2946 by decide,
    ←table_sound 1473 (by decide) (by decide),
    ←table_sound 2946 (by decide) (by decide)]
  decide +kernel

theorem double_next (h : Prior n) (hx : 0 < x) (hy : 2*x+5892 ≤ y)
    (hn : y < n) :
    ∃ z, x < z ∧ z ≤ y ∧ z+5892 ≤ 2*(x+5892) ∧ 2^19*a x ≤ a z := by
  obtain ⟨u,hu,ho,ht,hb⟩ := odd_above (by decide : 0<1473) hx
  have he := h.scale twoPrime (by decide : 1 < 1473) hu (.inr ho) (by omega)
  have hh := Nat.mul_le_mul (double_record.trans he) (term_mono ht)
  rw [quot] at hh
  exact ⟨_,by omega,by omega,by omega,hh⟩

theorem double_estimate (h : Prior n) {x : ℕ} (hx : 0 < x) (hy : x ≤ y) (hn : y < n) :
    (y+5892)^19*a x ≤ (2*(x+5892))^19*a y := by
  by_cases he : 2*x+5892 ≤ y
  · obtain ⟨z,hz,ht,hs,hh⟩ := double_next h hx he hn
    have hg := double_estimate h (show 0 < z by omega) ht hn
    rw [Nat.mul_pow,Nat.mul_assoc (2^19)] at hg
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2^19)
    rw [Nat.mul_left_comm (2^19) ((y+5892)^19)]
    exact (Nat.mul_le_mul_left _ hh).trans (hg.trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs 19))))
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 19) (term_mono hy)
termination_by y-x
decreasing_by omega

theorem lower_nineteen (h : Prior n) (hy : 0 < y) (hn : y < n) :
    y^19 ≤ 11786^19 * a y := by
  have he := double_estimate h (by decide : 0<1) hy hn
  rw [show a 1=1 by decide,Nat.mul_one] at he
  exact (Nat.pow_le_pow_left (Nat.le_add_right _ 5892) _).trans he

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.double_record
#print axioms A211384Rounding.LastFall.double_next
#print axioms A211384Rounding.LastFall.double_estimate
#print axioms A211384Rounding.LastFall.lower_nineteen
