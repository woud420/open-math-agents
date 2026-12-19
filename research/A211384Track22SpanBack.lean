import A211384Track22SpanAny

/-!
# Moving a minimal jump comparison over a prime predecessor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem minimal_composite_any (hm : MinimalJump (r*y)) (hr : 1<r) (hy : 28≤y) :
    ∃ i, 26≤i ∧ y-2≤i ∧ i<y ∧ ¬IsPrime i ∧ Q r i<Q r y := by
  by_cases hp : IsPrime (y-1)
  · have ho := odd_prime_not_even hp (by omega)
    have h₁ := divides (by omega : 2∣y-2)
    have h₂ := divides (by omega : 2∣y)
    rw [show a 2=3 by decide] at h₁ h₂
    have h₃ := hm.2.2 y (by omega) (lt_index hr (by omega)) (Nat.dvd_mul_left ..)
    rw [prime_step hp (by omega),show y-1-1=y-2 by omega] at h₃
    have h₄ : a y≤2*a (y-2) := by omega
    refine ⟨y-2,by omega,by omega,by omega,
      fun ht=>odd_prime_not_even ht (by omega) (by omega),?_⟩
    have he := term_mono (by
      have := Nat.mul_lt_mul_of_pos_left (by omega : y-2<y) (by omega : 0<r)
      omega : r*(y-2)≤r*y-1)
    apply Nat.lt_of_mul_lt_mul_right (a:=a y)
    rw [quot]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left _ h₄)
      (by rw [Nat.mul_left_comm,quot];exact Nat.mul_le_mul_left _ he)) hm.2.1
  exact ⟨y-1,by omega,by omega,by omega,hp,minimal_loss hm hr (by omega)⟩

end A211384Rounding
#print axioms A211384Rounding.minimal_composite_any
