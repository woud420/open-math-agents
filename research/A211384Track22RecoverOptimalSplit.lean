import A211384Track22RecoverOptimalFlat

/-!
# Positioning the half of the base below one third of the midpoint half
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem BestTie.twin_place (h : BestTie n z x (x+2)) (hp : x.Prime)
    (hq : (x+2).Prime) (hs : 2*s=x+1) :
    ∃ b, 2 < b ∧ b < z ∧ z+1 ≤ 2*b ∧ 3*b ≤ s := by
  have hz := h.after_two
  have hb := h.twin_band hp hq
  have ht := (h.twin_square hp hq).1
  have hh : 3 ∣ 2*s := by
    by_contra he
    have hl : 3 ∣ x ∨ 3 ∣ x+2 := by
      have h₀ : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
      rcases h₀ with h₀|h₀|h₀
      · exact .inl (Nat.dvd_of_mod_eq_zero h₀)
      · exact .inr (Nat.dvd_of_mod_eq_zero (by omega))
      exact (he (Nat.dvd_of_mod_eq_zero (by omega))).elim
    rcases hl with hu|hu
    · have := (Nat.dvd_prime hp).mp hu;omega
    have := (Nat.dvd_prime hq).mp hu;omega
  have he : 4 ≤ z := by omega
  exact ⟨z/2+1,by omega,by omega,by omega,by omega⟩

theorem BestTie.twin_order (h : BestTie n z x (x+2)) (hp : x.Prime)
    (hq : (x+2).Prime) (hs : 2*s=x+1) (hb : 2 < b) (hl : b < z)
    (hg : z+1 ≤ 2*b) (ht : 3*b ≤ s) :
    Q 2 b+1 ≤ Q 2 s ∧ 3*a b ≤ a s ∧
      a (x+1)^2*a z < a x*a (x+2)*(Q 2 b*a b) := by
  have hh := h.floor
  have hf := h.twin_band hp hq
  have hu := h.lower (by decide : 2 ≤ 2) hb ht (by omega)
  have hv := (h.twin_square hp hq).2
  have hz := h.after_two
  refine ⟨hu,?_,?_⟩
  · by_cases he : b=3
    · rw [he,show a 3=4 by decide]
      have := term_mono (show 6 ≤ s by omega)
      rw [show a 6=12 by decide] at this
      omega
    have ha := (h.previous (by decide : 1 < 2) (show 2*2 ≤ b by omega)
      (show 3*2 ≤ 6 by decide) (show 3*b < n by omega) (by
        rw [Nat.add_mul,Nat.one_mul];omega))
    rw [show a 6=12 by decide,show a 2=3 by decide] at ha
    have := term_mono ht
    rcases ha with hh|hh <;> omega
  rw [quot]
  exact hv.trans_le (Nat.mul_le_mul_left _ (term_mono hg))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.twin_place
#print axioms A211384Rounding.LastFall.BestTie.twin_order
