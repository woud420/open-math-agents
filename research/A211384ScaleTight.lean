import A211384ScaleGap
import A211384ScaleMinimal

/-!
# Separation between a prime and every complementary subproduct
-/
namespace A211384Greedy
set_option exponentiation.threshold 450
open Filter OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC

/-- Uniform in n. The second factor b can be an arbitrary positive divisor
of n/p, on either side of p. -/
theorem Tight.separation :
    ∃ N : ℕ, ∀ {n p b : ℕ}, Tight n → p.Prime → p*b ∣ n → N ≤ max p b →
      min p b ^ 401 < max p b ^ 400 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp A211384Scale.coprime_product
  refine ⟨N,?_⟩
  intro n p b h hp hd hl
  have hb := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hd (by have := h.bad.1;omega))
  obtain ⟨_,he,hu⟩ := h.prime hp ((dvd_mul_right ..).trans hd)
  have hc : (a (n-1)).Coprime (a n) := by rw [h.bad.2.2.2.2];simp
  exact hN _ hl p b hp.two_le hb rfl
    ((hc.of_dvd_left (term_dvd he)).of_dvd_right (term_dvd ((dvd_mul_left ..).trans hd)))
    hu (h.mul hd).le

theorem Tight.no_large_square :
    ∃ N : ℕ, ∀ {n p : ℕ}, Tight n → p.Prime → p^2 ∣ n → p < N := by
  obtain ⟨N,hN⟩ := Tight.separation
  refine ⟨N,?_⟩
  intro n p h hp hd
  by_contra! hl
  have ht := hN h hp (show p*p ∣ n by rwa [←sq]) (by simpa)
  rw [min_self,max_self] at ht
  exact ht.not_ge (Nat.pow_le_pow_right hp.pos (by decide))

end A211384Greedy

#print axioms A211384Greedy.Tight.separation
#print axioms A211384Greedy.Tight.no_large_square
