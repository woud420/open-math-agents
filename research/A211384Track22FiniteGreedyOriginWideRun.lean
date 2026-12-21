import A211384Track22FiniteGreedyOriginWideRound

/-!
# Lifting every covering quotient while keeping the next coefficient odd
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.origin_wide_run (h : Prior n) (hw : 1<w)
    (S : Finset Nat) (f : Nat → Nat)
    (hf : ∀ i∈S,0<f i) (hu : 0<u) (ho : ¬2∣u)
    (hb : ((∏ i∈S,f i)*(u+1))*w≤v) (hv : v<n) :
    (∏ i∈S,Q (f i) w)*a (u*w)≤a v := by
  induction S using Finset.induction_on generalizing u with
  | empty =>
    simp only [Finset.prod_empty,Nat.one_mul,Nat.succ_mul] at hb ⊢
    exact term_mono (by omega)
  | insert i S hi ih =>
    have hh := hf i (Finset.mem_insert_self ..)
    have hs := fun j (hj : j∈S)=>hf j (Finset.mem_insert_of_mem hj)
    have h₁ : ∃ k,0<k ∧ ¬2∣k ∧ f i*u≤k ∧ k+1≤f i*(u+1) := by
      rw [Nat.mul_succ]
      by_cases ht : 2∣f i*u
      · have hl : 2≤f i := by
          by_contra! hx
          rw [show f i=1 by omega,Nat.one_mul] at ht
          contradiction
        exact ⟨f i*u+1,by omega,by omega,by omega,by omega⟩
      exact ⟨f i*u,by omega,ht,le_rfl,by omega⟩
    obtain ⟨k,hk,ho',ha,he⟩ := h₁
    rw [Finset.prod_insert hi,Nat.mul_comm (f i),Nat.mul_assoc (∏ j∈S,f j)] at hb
    have hb' := le_trans (Nat.mul_le_mul_right w
      (Nat.mul_le_mul_left (∏ j∈S,f j) he)) hb
    have hu' := ih hs hk ho' hb'
    have hm : 0<∏ j∈S,f j := Finset.prod_pos hs
    have hl : f i*(u*w)<n := by
      rw [←Nat.mul_assoc]
      exact lt_of_le_of_lt (le_trans (Nat.mul_le_mul_right w
        (le_trans (show f i*u≤k+1 by omega) (Nat.le_mul_of_pos_left _ hm))) hb') hv
    have hp := Nat.mul_le_mul_right (a (u*w)) (h.row hh hu hw (.inr ho) hl)
    rw [quot] at hp
    rw [Finset.prod_insert hi,Nat.mul_comm (Q ..),Nat.mul_assoc]
    apply le_trans _ hu'
    apply Nat.mul_le_mul_left
    rw [←Nat.mul_assoc] at hp
    exact le_trans hp (term_mono (Nat.mul_le_mul_right _ ha))

end A211384Rounding
#print axioms A211384Rounding.Prior.origin_wide_run
