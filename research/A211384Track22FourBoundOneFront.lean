import A211384Track22FourBoundOnePeel

/-!
# A lower center must precede a failed square transfer
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem AboveTwo.single_front (hg : AboveTwo) (hp : IsPrime p) (hi : 17≤p)
    (b c w : Nat) :
    ∃ u, ∀ n A d l, SingleSet n b p A → (d::l).Pairwise (· < ·) →
      (∀ i∈d::l, Removed p A i) → Q p A≤c*fee p (d::l) → ¬SinglePair p A w → d<u := by
  obtain ⟨k,m,hk⟩ := off_five_plan hp hi
  obtain ⟨t,ht⟩ := hg.mixed_length b
  let B := b+c+2
  obtain ⟨i,hi'⟩ := hg.quotients (by omega : 3≤p) (b^(5*p+7)*c)
  obtain ⟨j,hj⟩ := hg.fo_separate B ((5*p+7)*t+1)
  refine ⟨i+j+p+w+10000,?_⟩
  intro n A d l f ho hl hm he
  apply Nat.lt_of_not_ge
  intro hd
  obtain ⟨hd',hl'⟩ := List.forall_mem_cons.mp hl
  obtain ⟨h₁,h₂,_⟩ := f.part_pair hd'.dvd (by omega)
  cases l with
  | nil =>
    rw [fee_cons,fee_nil,Nat.mul_one] at hm
    have hh := f.link hk hd' (.inr rfl) (hd'.lt f.pos) (by omega)
      (fun h=>by have := h.1;have := f.top hd' (by omega);omega)
    have hh' := single_last (k:=1) (c:=c) (by omega) (by omega) hh (by rwa [Nat.one_mul])
    rw [Nat.mul_one] at hh'
    exact Nat.not_le_of_lt (hi' d (by omega)) hh'
  | cons y l =>
    obtain ⟨ho',hs⟩ := List.pairwise_cons.mp ho
    have ha := ho' y (.head _)
    have hy := hl' y (.head _)
    obtain ⟨h₃,h₄,h₅⟩ := f.part_pair hy.dvd (by omega)
    have hh := ht n p A f.toOddBand (y::l) hs hl'
    have h₆ := (f.separate hd' hy ha).1
    apply Nat.not_le_of_lt (hj n p d y f.before hp (by omega)
      (by omega) (by omega) (by omega) h₅ (by unfold B;omega)
      (by unfold B;omega) (by unfold B;omega))
    apply Nat.le_of_mul_le_mul_right _ (fee_pos (by omega : 0<p) f.pos hl')
    apply Nat.le_trans (f.peel hk hd' (by omega) hs hl' ha ?_)
    · apply Nat.le_trans (Nat.mul_le_mul_left _ hm)
      rw [fee_cons,←Nat.mul_assoc _ c,←Nat.pow_mul,Nat.pow_succ B,←Nat.mul_assoc]
      rw [List.length_cons] at hh
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_trans
        (Nat.pow_le_pow_left (by unfold B;omega : b≤B) _)
        (Nat.pow_le_pow_right (by unfold B;omega) (Nat.mul_le_mul_left _ hh)))
        (by unfold B;omega)))
    intro x y z hx hy hz hu hv hh hh'
    exact he ⟨x,y,z,hx,hy,hz,by omega,(f.separate hx hy hv).1,(f.separate hy hz hh).1,hh'⟩

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.single_front
