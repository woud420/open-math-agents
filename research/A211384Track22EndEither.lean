import A211384Track22EndWide

/-!
# Removing the lower restriction on the smaller prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem EndCost.wide_two (he : EndCost 2 q x b) (h : Prior (2*(2*(q*x))))
    (hq : 120≤q) (ho : ¬2∣q) (hx : 2≤x) :
    ∃ d, x≤2*d ∧ q≤2*d ∧ 2*d<2*(2*(q*x)) ∧ Q 2 d≤b^2 := by
  have hh := Nat.mul_le_mul_right x hq
  have hh' := Nat.mul_le_mul_left q hx
  rw [Nat.mul_comm q 2] at hh'
  let d := (q*x+2)/3
  have hd : q*x≤3*d ∧ 3*d≤q*x+2 := by unfold d;omega
  have h₁ : (q-2)*x=q*x-2*x := Nat.sub_mul ..
  have h₂ : (2*q-1)*x=2*(q*x)-x := by rw [Nat.sub_mul,Nat.one_mul,Nat.mul_assoc]
  have hu := h.row (by decide : 0<2) (by omega : 0<q-2) (by omega : 1<x)
    (.inr (by omega)) (by omega)
  have hv := h.row (by decide : 0<2) (by omega : 0<2*q-1) (by omega : 1<x)
    (.inr (by omega)) (by omega)
  have hr := tri_disjoint (Nat.le_refl ((q-2)*x))
    (by omega : 2*((q-2)*x)≤(2*q-1)*x) (by omega : (2*q-1)*x≤2*(q*x))
  have h₃ := Nat.le_trans (Nat.mul_le_mul_right (a ((q-2)*x)) (Nat.mul_le_mul hv hu)) hr
  rw [←Nat.pow_two] at h₃
  refine ⟨d,by omega,by omega,by omega,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<d))
  rw [quot]
  exact Nat.le_trans (term_mono (by omega : 2*d≤(q-2)*x))
    (he.compare (by omega) (by decide) (by omega)
      h₃ (h.end_square (by decide : ¬2∣3) (by omega) hd.1 (by omega)))

theorem EndCost.either_prime (he : EndCost p q x b) (h : Prior (2*(p*(q*x))))
    (hp : IsPrime p) (hq : IsPrime q) (hl : p<q) (hx : p≤x) (hu : 120≤q) :
    ∃ d, x≤2*d ∧ q≤2*d ∧ 2*d<2*(p*(q*x)) ∧ Q 2 d≤b^2 := by
  have hp' := hp.large
  by_cases ht : p=2
  · subst p
    exact he.wide_two h hu (odd_prime_not_even hq (by omega)) hx
  exact he.wide h (by omega) (odd_prime_not_even hp (by omega)) hl hx hu

end A211384Rounding
#print axioms A211384Rounding.EndCost.wide_two
#print axioms A211384Rounding.EndCost.either_prime
