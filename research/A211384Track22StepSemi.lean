import A211384Track22StepFive

/-!
# A semiprime step increases by at most four fifths
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem step_early (hx : 3≤x) (hu : x<40) : 5*a x≤9*a (x-1) := by
  have hh : ∀ i : Fin 40, 3≤i.val → 5*a i.val≤9*a (i.val-1) := by decide +kernel
  exact hh ⟨x,hu⟩ hx

theorem Prior.step_even (h : Prior n) (hp : IsPrime p) (hl : 40≤2*p)
    (hn : 2*p<n) : 5*modulus (2*p)≤4*a (2*p-1) := by
  have hm := semi_mod twoPrime hp
  rw [show a 2=3 by decide] at hm
  have ht := prime_ratio hp (by omega)
  have hh := Nat.mul_le_mul_right (a (p-1))
    (h.step_five (by omega : 19≤p-1) (by omega))
  rw [quot] at hh
  have := term_mono (by omega : 2*(p-1)≤2*p-1)
  omega

theorem Prior.step_semi (h : Prior n) (hp : IsPrime p) (hq : IsPrime q) (hn : p*q<n) :
    5*a (p*q)≤9*a (p*q-1) := by
  have ht := Nat.mul_le_mul hp.large hq.large
  by_cases he : p*q<40
  · exact step_early (by omega) he
  have hm : 5*modulus (p*q)≤4*a (p*q-1) := by
    by_cases h₁ : p=2
    · subst p
      exact h.step_even hq (by omega) hn
    by_cases h₂ : q=2
    · subst q
      rw [Nat.mul_comm p 2] at hn he ⊢
      exact h.step_even hp (by omega) hn
    have hp' := hp.large
    have hq' := hq.large
    have ho := offset_not_even (odd_prime_not_even hp (by omega))
      (odd_prime_not_even hq (by omega))
    have ha : p*q=2*(p*q/2)+1 := by omega
    have hs := offset_semi h hp hq ha (by omega)
    rw [←ha] at hs
    have hh := Nat.mul_le_mul_right (a (p*q/2))
      (h.step_five (by omega : 19≤p*q/2) (by omega))
    rw [quot,show 2*(p*q/2)=p*q-1 by omega] at hh
    omega
  have := step_le (by omega : 3≤p*q)
  omega

end A211384Rounding
#print axioms A211384Rounding.step_early
#print axioms A211384Rounding.Prior.step_even
#print axioms A211384Rounding.Prior.step_semi
