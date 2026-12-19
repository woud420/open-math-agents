import A211384Track22OffsetLFiveStep

/-!
# Choosing the number of factors of five and the final multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

structure OffFivePlan (p k m : Nat) : Prop where
  mode : m=3 ∨ m=5 ∨ m=7
  room : 17*4^k≤p
  span : p≤10*m*5^k
  five : m=5 → 21*4^k≤p ∧ 5*p<240*5^k
  seven : m=7 → 53*4^k≤p

theorem off_five_region (hp : 17≤p) :
    ∃ k, 17*4^k≤p ∧ p≤70*5^k := by
  suffices ∀ j, p≤70*5^j → ∃ k, 17*4^k≤p ∧ p≤70*5^k by
    have hl : ∀ i : Nat, i<5^i := by
      intro i
      induction i with
      | zero => decide
      | succ i ih => rw [Nat.pow_succ];omega
    have h := hl p
    exact this p (by omega)
  intro j hj
  induction j with
  | zero => exact ⟨0,hp,hj⟩
  | succ j ih =>
    by_cases hh : p≤70*5^j
    · exact ih hh
    have := Nat.pow_le_pow_left (by decide : 4≤5) j
    exact ⟨j+1,by rw [Nat.pow_succ];omega,hj⟩

theorem off_five_plan (hp : IsPrime p) (hi : 17≤p) :
    ∃ k m, OffFivePlan p k m := by
  obtain ⟨k,hk,hu⟩ := off_five_region hi
  have hm := Nat.pow_le_pow_left (by decide : 4≤5) k
  by_cases hh : p≤30*5^k
  · exact ⟨k,3,.inl rfl,hk,by omega,by omega,by omega⟩
  by_cases hf : p<48*5^k
  · exact ⟨k,5,.inr (.inl rfl),hk,by omega,by omega,by omega⟩
  refine ⟨k,7,.inr (.inr rfl),hk,by omega,by omega,?_⟩
  intro _
  cases k with
  | succ k =>
    have := Nat.pow_le_pow_left (by decide : 4≤5) k
    rw [Nat.pow_succ] at hf ⊢
    omega
  | zero =>
    have := odd_prime_not_even hp (by omega)
    have h₁ : ¬7∣p := by intro hd;rcases hp.factors 7 hd with h|h <;> omega
    have h₂ : ¬3∣p := by intro hd;rcases hp.factors 3 hd with h|h <;> omega
    rw [Nat.pow_zero] at hf ⊢
    have : p≠49 := by intro he;exact h₁ (by rw [he];decide)
    have : p≠51 := by intro he;exact h₂ (by rw [he];decide)
    omega

end A211384Rounding
#print axioms A211384Rounding.off_five_region
#print axioms A211384Rounding.off_five_plan
