import A211384Track22MixedRepeat

/-!
# A lower bound on odd prime factors of the successor of a repeated prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.repeat_least (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n x p, OddBand n b x → IsPrime p → p^2∣x → w≤p →
      ∀ r, IsPrime r → r≠2 → r∣p+1 → 37≤r := by
  obtain ⟨u,hu⟩ := hg.repeat_centers b
  obtain ⟨v,hv⟩ := hg.triples.isolated b
  obtain ⟨t,ht⟩ := hg.low_previous b
  refine ⟨u+40*v+t+1000,?_⟩
  intro n x p h hp hd hw r hr he hr'
  obtain ⟨hi,hn,h₁,h₂,h₃⟩ := hu _ _ _ h hp hd (by omega)
  have hh := hr.large
  have ho := odd_prime_not_even hr (by omega)
  have h₄ := ht _ _ h.before (by omega) (by omega) h₁ (no_three_prime hp)
  have h₅ := h.before.low_div (show 3∣p-1 by omega) (by decide) (by omega) (by omega) h₄
  obtain ⟨d,hd'⟩ := hr'
  apply Nat.le_of_not_gt
  intro hl
  have ht' := Nat.mul_le_mul_right d (by omega : r≤35)
  have hf : OffsetEven n b (3*(p+1)) :=
    ⟨h.before,by omega,by omega,by rw [show 2*(3*(p+1))=6*(p+1) by omega];exact h₃⟩
  have ha := (hf.part (by rw [hd',Nat.mul_left_comm] : 3*(p+1)=r*(3*d)) ho).low
  have hb : r≠3 := by intro hh';rw [hh'] at hd';omega
  by_cases hk : r≤5
  · have := Nat.mul_le_mul_right d hk
    have := Nat.mul_le_mul_right d (by omega : 5≤r)
    exact hv n p _ h.before (by omega) (by omega) (by omega) (by omega) h₁ ha
  have h₆ := Nat.mul_le_mul_right d (by omega : 7≤r)
  by_cases hk : r≤11
  · have := Nat.mul_le_mul_right d hk
    exact hv n _ p h.before (by omega) (by omega) (by omega) (by omega) ha h₁
  by_cases hk : r≤17
  · have := Nat.mul_le_mul_right d hk
    have := Nat.mul_le_mul_right d (by omega : 12≤r)
    exact hv n _ _ h.before (by omega) (by omega) (by omega) (by omega) h₅ ha
  have := Nat.mul_le_mul_right d (by omega : 19≤r)
  exact hv n _ _ h.before (by omega) (by omega) (by omega) (by omega) ha h₅

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.repeat_least
