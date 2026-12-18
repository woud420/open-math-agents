import A211384Track21TripleFar

/-!
# Larger earlier bases for first decreases with two odd primes
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19


set_option exponentiation.threshold 5000 in
theorem First.four_floor (h : First p q z) (hp : 5≤p) (hq : p≤q) (ht : 3565247400≤q*z) :
    625000<z := by
  have hz := h.hz
  by_contra! hh
  by_cases hl : p≤8
  · have hg := Nat.mul_le_mul_right (q*z) (show 4≤p by omega)
    have h₀ := high_four_far h.prior (by rwa [mul_assoc]) ht
    have h₁ := increasing.monotone hg
    rw [mult_eq,mult_eq p] at h₁
    have hi := (by decide +kernel : 2^3000≤2^3568).trans (h₀.le.trans (Nat.le_of_mul_le_mul_right h₁ (pos _ (by omega))))
    have h₂ := Nat.mul_lt_mul_of_pos_right (hi.trans_lt h.hd) (pos z (by omega))
    rw [←mult_eq] at h₂
    exact h₂.not_ge ((increasing.monotone (Nat.mul_le_mul_right z hl)).trans (high_four_cap (by omega) hh))
  obtain ⟨i,y,hi,ho,hy,ha,hb,hc⟩ := fit_eight h.hp (by omega) hq
  have hu : i*y*(4*(2*z))<q*p*z := by
    rw [←mul_assoc 4 2,←mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hc (by omega)
  have ha' : q*z≤ i*(2*z) := by rw [←mul_assoc];exact Nat.mul_le_mul_right _ ha
  have hb' : p*z≤y*(4*(2*z)) := by rw [←mul_assoc 4 2,←mul_assoc];exact Nat.mul_le_mul_right _ hb
  have h₁ := (h.swap.dilate (by omega) hi hy (.inl ho) hu ha' hb' rfl).1
  have h₂ : 4*(i*(2*z))<q*p*z := by
    apply lt_of_le_of_lt _ hu
    rw [show i*y*(4*(2*z))=y*(4*(i*(2*z))) by ring]
    exact Nat.le_mul_of_pos_left _ hy
  have h₃ := Nat.mul_le_mul_right (a z) ((by decide +kernel : 2^3000≤2^3568).trans (high_four_far h.swap.prior h₂.le (by omega)).le)
  rw [←mul_assoc 4 2] at h₁
  exact (h₃.trans_lt h₁).not_ge (high_four_cap (by omega) hh)


theorem First.four_threshold (h : First p q z) (hp : 5≤p) (hq : p≤q) (hl : 25000≤q) :
    625000<z := by
  have hz := h.five_floor hp hq
  exact h.four_floor hp hq ((by decide : 3565247400≤25000*142643).trans (Nat.mul_le_mul hl hz))

set_option exponentiation.threshold 3000 in
theorem First.ternary_threshold (h : First 3 q z) (hl : 5007974400≤q*z) :
    1250000<z := by
  have hz := h.hz
  by_contra! hh
  have h₀ := high_three_cap (by decide : 3≤4) (by omega : 0<z) hh
  have h₁ := high_three_far h.prior (le_of_eq (mul_assoc 3 q z).symm) hl
  exact (h₁.trans h.hd).not_ge (h₀.trans (by decide +kernel))

theorem TopBase.odd_threshold (h : TopBase p q z) (hp : 3≤p) (hq : p≤q) (hl : 41426≤q) :
    625000<z ∧ (p=3 → 1250000<z) := by
  by_cases he : p=3
  · subst p
    have hz := h.ternary_floor
    have h₀ := h.toFirst.ternary_threshold ((by decide : 5007974400≤41426*120890).trans
      (Nat.mul_le_mul hl hz))
    omega
  have := h.hp.eq_two_or_odd
  have := h.toFirst.four_threshold (by omega) hq (by omega)
  omega

theorem TopBase.odd_right (h : TopBase p q z) (hp : 3≤p) (hq : p≤q) (hl : z≤q) :
    625000<z ∧ (p=3 → 1250000<z) := by
  apply h.odd_threshold hp hq
  by_cases he : p=3
  · subst p
    have := h.ternary_floor
    omega
  have := h.hp.eq_two_or_odd
  have := h.toFirst.five_floor (by omega) hq
  omega

end A211384Track20
#print axioms A211384Track20.First.four_floor
#print axioms A211384Track20.First.four_threshold
#print axioms A211384Track20.First.ternary_threshold
#print axioms A211384Track20.TopBase.odd_threshold
#print axioms A211384Track20.TopBase.odd_right
