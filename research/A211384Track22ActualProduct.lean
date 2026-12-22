import A211384Track22ActualProper

/-!
# Small factors of a doubling loss above the fourfold threshold
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.cheap (h : FirstTilt n z (2*z) y) (hy : 4*z ≤ y)
    (hz : 301 ≤ z) (hp : 5 ≤ p) (hp' : p ≤ 8) (he : p*q=y) :
    a p * a q < modulus y := by
  have hn := h.floor
  have hs := (h.binary (by omega)).2
  have hu := term_mono hp'
  rw [show a 8 = 18 by decide] at hu
  by_cases hq : q ≤ z
  · have hh := h.relative (by omega) (by omega : 2*(2*z) ≤ y)
    have hr := binary_at_fifty.trans (h.binary_pre (by decide) (by omega : 3*50 ≤ 2*z)
      (by omega))
    exact (Nat.mul_le_mul (hu.trans (by omega : 18 ≤ Q 2 (2*z))) (term_mono hq)).trans_lt hh
  let b := z/2
  have hb : 150 ≤ b ∧ 2*b ≤ z ∧ 2*z ≤ 5*b := by unfold b; omega
  have hh := (h.by_two hb.1 (by omega)).trans (term_mono hb.2.1)
  have hv := h.previous (by omega : 1 < b) (by omega : 2*b ≤ q)
    (by omega : 3*b ≤ 2*z) (by omega : y < n) (by
      have ht := Nat.mul_le_mul_left q hb.2.2
      rw [←Nat.mul_assoc q 5,Nat.mul_comm q 5] at ht
      have hpq := Nat.mul_le_mul_right b (Nat.mul_le_mul_right q hp)
      rw [he] at hpq
      rw [Nat.add_mul,Nat.one_mul]
      omega)
  have hc := Nat.mul_le_mul_left (Q 2 z * a q) (show a p * a b ≤ a z by
    exact (Nat.mul_le_mul_right _ (by omega : a p ≤ 24)).trans hh)
  have hl : Q 2 z * (a p * a q) * a b ≤ a q * a (2*z) := by
    rw [←quot 2 z]
    exact (le_of_eq (by ac_rfl : Q 2 z*(a p*a q)*a b = (Q 2 z*a q)*(a p*a b))).trans
      (hc.trans (le_of_eq (by ac_rfl)))
  have hl' := Nat.le_of_mul_le_mul_right (hl.trans hv) (positive (by omega))
  have ht := crossing_limit (by decide : 0 < 2) (by omega : 3 ≤ y) hs.2.1 hs.1
  exact Nat.lt_of_mul_lt_mul_left (hl'.trans_lt ht)

theorem FirstTilt.semi_binary (h : FirstTilt n z (2*z) y)
    (hy : 3*z < y) (hp : p.Prime) (hq : q.Prime) (hl : 540 ≤ q) (he : p*q=y) :
    p=2 ∨ p=3 ∨ ((p=5 ∨ p=7) ∧ y < 4*z) := by
  have hm := semi_mod (prime_iff.mpr hp) (prime_iff.mpr hq)
  rw [he] at hm
  have hh : p < 9 := lt_of_not_ge fun hu => hm.not_gt (h.binary_factor hy hu (by omega) he)
  by_cases hg : 5 ≤ p
  · have hv : p=5 ∨ p=7 := by interval_cases p <;> first | omega | revert hp; decide
    refine .inr (.inr ⟨hv,lt_of_not_ge fun hj => ?_⟩)
    by_cases hz : 301 ≤ z
    · exact hm.not_gt (h.cheap hj hz hg (by omega) he)
    have ht := Nat.mul_le_mul_right q hg
    have hs := h.small.2
    omega
  have := hp.two_le
  have h4 : p ≠ 4 := fun he => (by decide : ¬Nat.Prime 4) (he ▸ hp)
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.cheap
#print axioms A211384Rounding.LastFall.FirstTilt.semi_binary
