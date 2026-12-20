import A211384Track22FiniteGreedyOriginGain

/-!
# A polynomial loss margin survives restricted greedy charges at each chosen row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_product_le (hx : x^2≤z) (hy : y^2≤z) : x*y≤z := by
  rw [Nat.pow_two] at hx hy
  rcases le_total x y with h|h
  · exact le_trans (Nat.mul_le_mul_right _ h) hy
  exact le_trans (Nat.mul_le_mul_left _ h) hx

theorem Peak.origin_rate_family (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hb : 72≤jointBits z) (hc : 0<c) (hm : 0<m) (he : (2*(c*m))^2≤a (z-1)) :
    ∃ l, OriginFamily p q z (originCutoff z (originRateCut z)*c) (originRate z) m l := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz' := Nat.zero_lt_of_lt h.base
  obtain ⟨_,ha,hb'⟩ := h.step_resets (by omega) (by omega) hs hf
  have hg := h.before.origin_rate_cost (Nat.le_mul_of_pos_left z (Nat.mul_pos hp hq)) h.base hb
  have h₀ : 2*(m*originRate z^(primeRows z).card*(originCutoff z (originRateCut z)*c))
      ≤ a (z-1) := le_trans (Nat.le_of_eq (by ac_rfl)) (origin_product_le he hg)
  have h₁ : m*originRate z^(primeRows z).card*(originCutoff z (originRateCut z)*c)
      ≤ slots p q z := by omega
  have hd : 0<originCutoff z (originRateCut z)*c :=
    Nat.mul_pos (Nat.pow_pos (Nat.lcmUpto_pos _)) hc
  apply origin_family_count h.pair.left h.pair.right hz' ha hb' hd (Nat.two_pow_pos _) hm
  have hu := requirement_pos hp hq hz'
  have hv := (residual_spec hu).mp (Nat.dvd_refl
    (residual (requirement p q z) (originCutoff z (originRateCut z)*c)))
  apply Nat.lt_of_mul_lt_mul_right (a:=originCutoff z (originRateCut z)*c)
  apply lt_of_eq_of_lt (by ac_rfl) (lt_of_lt_of_le
    (lt_of_le_of_lt (Nat.mul_le_mul_right (cornerNum p q z) h₁)
      (corner_num_slots h.pair.left.large h.pair.right.large hz').1) _)
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_dvd_of_pos (residual_dvd ..) hu) hd) hv

end A211384Rounding
#print axioms A211384Rounding.origin_product_le
#print axioms A211384Rounding.Peak.origin_rate_family
