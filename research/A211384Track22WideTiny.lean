import A211384Track22WideExit

/-!
# At every composite cofactor the second test must fail or lack the one-sided bound
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem second_no_fit (h : Peak p r (q*x)) (hq : IsPrime q) (hx : 1<x)
    (hc : ¬IsPrime x) (hn : a (q*x)≠modulus (q*x)) (hb : 0<b)
    (hs : (test p r (q*x)).oneSided b) : ¬(test p r (q*x)).fits b := by
  intro hf
  by_cases he : 24≤q*x
  · exact hn (h.step_resets he hb hs hf).1
  by_cases hi : 11≤q*x
  · exact h.step_failure hi hb hs (step_early (by omega) (by omega)) hf
  have hq' := hq.large
  have ht : 4≤x := by
    have h₁ : x≠2 := fun hh=>hc (by rw [hh];exact twoPrime)
    have h₂ : x≠3 := fun hh=>hc (by rw [hh];exact threePrime)
    omega
  have hu := Nat.mul_le_mul_left q ht
  have hv := Nat.mul_le_mul_right x hq'
  have h₀ : x≠5 := fun hh=>hc (by rw [hh];exact fivePrime)
  have ha := h.ridge_ratio (by omega) hb hs hf
  rw [show q*x=8 by have : x=4 := by omega
                    have : q=2 := by omega
                    subst q;subst x;decide] at ha
  exact (by decide : ¬2*(8-2)*a (8-1)<(8-1)*a 8) ha


set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem second_tiny (hq : IsPrime q) (hx : 1<x) (hc : ¬IsPrime x)
    (hu : a (q*x)=a (q*x-1)+1) : 26≤q*x := by
  have ht : ∀ i : Fin 26, 4≤i.val → a i.val = a (i.val-1)+1 →
      i.val=5 ∨ i.val=7 ∨ i.val=10 ∨ i.val=11 ∨ i.val=13 ∨ i.val=17 ∨
      i.val=19 ∨ i.val=23 ∨ i.val=25 := by decide +kernel
  have hq' := hq.large
  have h₁ : x≠2 := fun hh=>hc (by rw [hh];exact twoPrime)
  have h₂ : x≠3 := fun hh=>hc (by rw [hh];exact threePrime)
  have h₃ : x≠5 := fun hh=>hc (by rw [hh];exact fivePrime)
  have hv := Nat.mul_le_mul_left q (by omega : 4≤x)
  have hw := Nat.mul_le_mul_right x hq'
  apply Nat.le_of_not_lt
  intro hl
  have hh := ht ⟨q*x,hl⟩ (by change 4≤q*x;omega) hu
  simp only at hh
  have h₄ : q≠4 := by
    intro hh'
    rw [hh'] at hq
    rcases hq.factors 2 (by decide) with he|he <;> omega
  have h₅ : q≠6 := by
    intro hh'
    rw [hh'] at hq
    rcases hq.factors 2 (by decide) with he|he <;> omega
  have : q=2 ∨ q=3 ∨ q=5 := by omega
  rcases this with rfl|rfl|rfl <;> omega

end A211384Rounding
#print axioms A211384Rounding.second_no_fit
#print axioms A211384Rounding.second_tiny
