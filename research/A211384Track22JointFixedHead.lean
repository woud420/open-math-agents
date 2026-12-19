import A211384Track22JointFixedChain

/-!
# Bounding the first deletion by comparison to the second
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.fixed_head (hg : AboveTwo) (g : FixedPlan p k) (b c : Nat) :
    ∃ u, ∀ n x w d l, FixedTrial n b p x w → (d::l).Pairwise (· < ·) →
      (∀ y∈d::l, FixedEntry p x w y) → Q p x≤c*fee p (d::l) → d<u := by
  obtain ⟨t,ht⟩ := hg.mixed_length b
  let B := b+c+2
  have hp := g.lower
  obtain ⟨i,hi⟩ := hg.quotients (by omega : 3≤p) (c*b^k)
  obtain ⟨j,hj⟩ := hg.fo_separate B (k*t+1)
  refine ⟨i+j+p+10,?_⟩
  intro n x w d l f ho hl hm
  apply Nat.lt_of_not_ge
  intro hd
  obtain ⟨hd',hl'⟩ := List.forall_mem_cons.mp hl
  obtain ⟨h₁,h₂,_⟩ := f.pair hd'
  cases l with
  | nil =>
    obtain ⟨h₃,h₄,h₅⟩ := f.endpoint hd'
    have he := g.square f.before (hd'.room f.large).1 (f.top hd') h₅ h₁ h₂ h₃ h₄
    rw [fee_cons,fee_nil,Nat.mul_one] at hm
    have hh := Nat.le_trans he (Nat.mul_le_mul_left _ hm)
    rw [Nat.pow_two,←Nat.mul_assoc,Nat.mul_comm (b^k)] at hh
    exact Nat.not_le_of_lt (hi d (by omega))
      (Nat.le_of_mul_le_mul_right hh (q_pos (by omega) (by omega)))
  | cons y l =>
    obtain ⟨ho',hs⟩ := List.pairwise_cons.mp ho
    have he := ho' y (.head _)
    have hy := hl' y (.head _)
    obtain ⟨h₃,h₄,h₅⟩ := f.pair hy
    have hh := ht n p x f.toOddBand (y::l) hs (fun i hi=>(hl' i hi).1)
    have h₆ := (f.class_two hd' hy he).1
    apply Nat.not_le_of_lt (hj n p d y f.before g.prime (by omega)
      (by omega) (by omega) (by omega) h₅ (by unfold B;omega)
      (by unfold B;omega) (by unfold B;omega))
    apply Nat.le_of_mul_le_mul_right _
      (fee_pos (by omega : 0<p) f.pos (l:=y::l) (fun i hi=>(hl' i hi).1))
    apply Nat.le_trans (f.chain g hd' he hs hl')
    apply Nat.le_trans (Nat.mul_le_mul_left _ hm)
    rw [fee_cons,←Nat.mul_assoc _ c,←Nat.pow_mul,Nat.pow_succ B,←Nat.mul_assoc]
    rw [List.length_cons] at hh
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_trans
      (Nat.pow_le_pow_left (by unfold B;omega : b≤B) _)
      (Nat.pow_le_pow_right (by unfold B;omega) (Nat.mul_le_mul_left _ hh)))
      (by unfold B;omega)))

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.fixed_head
