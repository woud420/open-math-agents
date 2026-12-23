import A211384Track22RecoverInnerApart

/-!
# The exceptional odd triple cannot repeat in the shorter interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem inner_odd (h : Prior n) (hn : y < n)
    (hp : IsPrime p) (hs : IsPrime s) (hr : IsPrime r) (ho : 2 < p)
    (hh : p < s) (hg : s < r) (hd : 0 < d)
    (he : (s*(r*d)).primeFactors.erase p = {r,s})
    (hl : 4*(p*(s*(r*d))) ≤ 6*y+6) :
    modulus (p*(s*(r*d)))*a (s*d) ≤ a y*a y := by
  rcases fit_odd hp hs hr ho hh hg with hf|⟨rfl,rfl,rfl⟩
  · have h₁ := Nat.le_mul_of_pos_right r hd
    have h₂ := Nat.le_mul_of_pos_left (r*d) (by omega : 0 < s)
    have h₃ := Nat.le_mul_of_pos_left (s*(r*d)) (by omega : 0 < p)
    exact hf.modulus_bound h hp hs (by omega) hg hd he (by omega) hn
  rw [← Nat.mul_assoc 5,show 5*7=35 by decide] at he
  rw [show 3*(5*(7*d))=105*d by omega]
  apply last_match hd he (by omega)
  exact h.origin_short_product (by decide : 0 < 3) (by decide : 0 < 3)
    (by omega : 1 < 7*d) (.inl (by decide)) (by omega) (by omega) (by omega) (by omega) le_rfl

theorem inner_even_long (h : Prior n) (hn : y < n)
    (hs : 5 ≤ s) (hg : s < r) (hd : 0 < d)
    (he : (s*(r*d)).primeFactors.erase 2 = {r,s})
    (hl : 4*(2*(s*(r*d))) ≤ 6*y+6) :
    modulus (2*(s*(r*d)))*a (s*d) ≤ a y*a y := by
  have hh := Nat.le_mul_of_pos_right r hd
  have hu := Nat.mul_le_mul_right (r*d) hs
  have hv := Nat.mul_le_mul_right d hg.le
  have hk : a (2*(s*d))*a (2*(r*d)) ≤ a y*a (r*d) :=
    h.origin_short_product (by decide : 0 < 2) (by decide : 0 < 3)
      (by omega : 1 < r*d) (.inr (by decide)) (by omega) (by omega) (by omega) (by omega) le_rfl
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0 < r*d))
  apply (triple_mod twoPrime (by omega) (by omega) hg hd he).trans
  exact (Nat.mul_le_mul hk (term_mono (by omega : s*(r*d) ≤ y))).trans (le_of_eq (by ac_rfl))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.inner_odd
#print axioms A211384Rounding.LastFall.inner_even_long
