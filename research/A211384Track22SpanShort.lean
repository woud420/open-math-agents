import A211384Track22SpanMinimal

/-!
# Locating any minimal jump beyond the initial segment
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option maxRecDepth 80000 in
set_option maxHeartbeats 20000000 in
theorem span_table : ∀ i : Fin 82, 3≤i.val → a i.val≤2*a (i.val-1) := by
  decide +kernel

theorem MinimalJump.large (hm : MinimalJump w) : 82≤w := by
  apply Nat.le_of_not_lt
  intro hl
  exact Nat.not_le_of_lt hm.2.1 (span_table ⟨w,hl⟩ hm.1)

theorem minimal_composite (hm : MinimalJump (r*(t*x))) (hr : IsPrime r) (ht : IsPrime t)
    (hc : ¬ThreeDistinct (r*(t*x))) (hl : r<t) (hx : 1<x) (he : Q r (t*x)=Q r x) :
    ∃ i, 26≤i ∧ t*x-2≤i ∧ i<t*x ∧ x<i ∧ ¬IsPrime i ∧ Q r i<Q r x := by
  have hv := hr.large
  have ht' := ht.large
  have hh := Nat.mul_lt_mul_of_pos_right hl (by omega : 0<x)
  have hu := Nat.mul_le_mul_left t (by omega : 2≤x)
  have h₁ := Nat.mul_le_mul_right x (by omega : 3≤t)
  have h₂ : 28≤t*x := by
    apply Nat.le_of_not_lt
    intro hy
    have := hm.large
    have hcov := all_or_extra hr ht (by omega) hc
    have h₀ : r≤x := by
      rcases hcov x hx (Nat.dvd_mul_left ..) with hd|hd <;>
        have := Nat.le_of_dvd (by omega : 0<x) hd <;> omega
    have h₄ : r≤3 := by
      apply Nat.le_of_not_lt
      intro h₄
      have h₅ := odd_prime_not_even hr (by omega)
      have := Nat.mul_le_mul (by omega : 6≤t) (by omega : 5≤x)
      omega
    have := Nat.mul_le_mul h₄ (by omega : t*x≤27)
    omega
  have h₃ := minimal_loss hm hv (by omega)
  have hb := Nat.le_mul_of_pos_right (Q r x) (positive (by omega : 0<x))
  rw [quot] at hb
  obtain ⟨i,hi,hj,hk,hc⟩ := low_composite (by omega : 0<r) (by omega : 4≤t*x-1)
    (by omega : Q r (t*x-1)<Q r x) (Nat.le_trans hb (term_mono (by omega)))
  exact ⟨i,by omega,by omega,by omega,by omega,hk,hc⟩

end A211384Rounding
#print axioms A211384Rounding.span_table
#print axioms A211384Rounding.MinimalJump.large
#print axioms A211384Rounding.minimal_composite
