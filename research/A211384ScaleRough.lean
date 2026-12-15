import A211384ScaleTight

/-!
# Uniform restrictions on all factors of a tight index
-/

namespace A211384Greedy
open Filter OMA.S_oeis_a211384 A211384ABC
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000

theorem Tight.rough (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, Tight n → ∀ p : ℕ, p.Prime → p ∣ n → B < p := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (SuperGrowth.above_two (a B) 3 1 (by decide) (by decide))
  filter_upwards [eventually_gt_atTop (B*N)] with n hn h p hp hd
  obtain ⟨hp₃,_⟩ := h.prime hp hd
  obtain ⟨x,rfl⟩ := hd
  by_contra! hl
  have hx : N ≤ x := by
    by_contra! he
    exact hn.not_ge (Nat.mul_le_mul hl he.le)
  have h₀ := hN x hx (p*x) (by rw [one_mul];exact Nat.mul_le_mul_right _ hp₃)
  rw [h.mul (dvd_refl _)] at h₀
  exact h₀.not_ge (Nat.mul_le_mul_right _ (increasing.monotone hl))

theorem Tight.uniform :
    ∀ᶠ n : ℕ in atTop, Tight n → ∀ p b : ℕ, p.Prime → p*b ∣ n →
      min p b ^ 401 < max p b ^ 400 := by
  obtain ⟨N,hN⟩ := Tight.separation
  filter_upwards [Tight.rough N] with n hn h p b hp hd
  exact hN h hp hd ((hn h p hp ((dvd_mul_right ..).trans hd)).le.trans (le_max_left ..))

theorem Tight.squarefree :
    ∀ᶠ n : ℕ in atTop, Tight n → Squarefree n := by
  filter_upwards [Tight.uniform] with n hn h
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  have h₀ := hn h p p hp hd
  rw [min_self,max_self] at h₀
  exact h₀.not_ge (Nat.pow_le_pow_right hp.pos (by decide))

theorem Tight.divisor_size :
    ∀ᶠ n : ℕ in atTop, Tight n → ∀ p : ℕ, p.Prime → p ∣ n → p^801 < n^400 := by
  filter_upwards [Tight.uniform] with n hn h p hp hd
  obtain ⟨hp₃,he,_⟩ := h.prime hp hd
  obtain ⟨b,rfl⟩ := hd
  have hb : 1 < b := by
    have h₀ := h.bad.1
    have h₁ := h.bad.2.1
    by_contra! hh
    interval_cases b <;> simp_all
  have h₂ : p-1 ∣ b-1 := by
    have h₀ := Nat.dvd_sub he (dvd_mul_right (p-1) b)
    have h₁ := Nat.le_mul_of_pos_left b hp.pos
    rwa [Nat.sub_mul,one_mul,show p*b-1-(p*b-b)=b-1 by omega] at h₀
  have h₃ : p ≤ b := by
    have := Nat.le_of_dvd (show 0 < b-1 by omega) h₂
    omega
  have h₄ := hn h p b hp (dvd_refl _)
  rw [min_eq_left h₃,max_eq_right h₃] at h₄
  rw [show 801=400+401 by decide,pow_add,mul_pow]
  exact Nat.mul_lt_mul_of_pos_left h₄ (pow_pos hp.pos _)

end A211384Greedy
#print axioms A211384Greedy.Tight.rough
#print axioms A211384Greedy.Tight.uniform
#print axioms A211384Greedy.Tight.squarefree
#print axioms A211384Greedy.Tight.divisor_size
