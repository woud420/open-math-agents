import A211384Track22FourBoundOneFront

/-!
# A fixed least prime forces a narrower pair later in the list
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem AboveTwo.single_threshold (hg : AboveTwo) (hp : IsPrime p) (hh : 17≤p)
    (b c w : Nat) :
    ∃ u, ∀ n A, SingleSet n b p A → a (p*A)≤c*modulus (p*A) → ¬SinglePair p A w → A<u := by
  obtain ⟨i,hi⟩ := hg.quotients (by omega : 3≤p) c
  obtain ⟨u,hu⟩ := hg.single_front hp hh b c w
  let C := c*a (p*u)
  obtain ⟨j,hj⟩ := hg.quotients (by omega : 3≤p) C
  obtain ⟨v,hv⟩ := hg.single_front hp hh b C w
  refine ⟨i+j+u*v+1,?_⟩
  intro n A h hm hs
  obtain ⟨l,ho,hl⟩ := removals (p:=p) h.pos
  have hf := deletion_bound hp h.pos hl hm
  have ha : ∀ i∈l, Removed p A i := fun i hi=>(hl i).mp hi
  cases l with
  | nil =>
    rw [fee_nil,Nat.mul_one] at hf
    have : A<i := Nat.lt_of_not_ge fun he => Nat.not_le_of_lt (hi A he) hf
    omega
  | cons d l =>
    have hd := hu n A d l h ho ha hf hs
    obtain ⟨hi',hj'⟩ := List.pairwise_cons.mp ho
    obtain ⟨hd',hk⟩ := List.forall_mem_cons.mp ha
    have he := bounded_transfer (p:=p) (Nat.pos_of_dvd_of_pos hd'.dvd h.pos) (Nat.le_of_lt hd)
    rw [fee_cons,←Nat.mul_assoc] at hf
    have hm' : Q p A≤C*fee p l :=
      Nat.le_trans hf (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he))
    cases l with
    | nil =>
      rw [fee_nil,Nat.mul_one] at hm'
      have : A<j := Nat.lt_of_not_ge fun he => Nat.not_le_of_lt (hj A he) hm'
      omega
    | cons y l =>
      have hy := hv n A y l h hj' hk hm' hs
      have := Nat.le_trans (hd'.product (hk y (.head _)) h.pos (hi' y (.head _)))
        (Nat.mul_le_mul (Nat.le_of_lt hd) (Nat.le_of_lt hy))
      omega

theorem AboveTwo.single_uniform (hg : AboveTwo) (b c w k : Nat) :
    ∃ u, ∀ n p A, SingleSet n b p A → a (p*A)≤c*modulus (p*A) → p≤k →
      ¬SinglePair p A w → p*A<u := by
  induction k with
  | zero => exact ⟨0,fun _ _ _ h _ he=>by have := h.lo;omega⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ := ih
    by_cases he : IsPrime (k+1) ∧ 17≤k+1
    · obtain ⟨u,hu⟩ := hg.single_threshold he.1 he.2 b c w
      refine ⟨v+(k+1)*u+1,?_⟩
      intro n p A h hm hp hs
      by_cases hl : p≤k
      · have := hv n p A h hm hl hs
        omega
      rw [show p=k+1 by omega] at h hm hs ⊢
      have := Nat.mul_le_mul_left (k+1) (Nat.le_of_lt (hu n A h hm hs))
      omega
    refine ⟨v,?_⟩
    intro n p A h hm hp hs
    apply hv n p A h hm _ hs
    exact Nat.le_of_not_gt (fun ha=>he (by rw [←show p=k+1 by omega];exact ⟨h.prime,h.lo⟩))

theorem AboveTwo.single_exception (hg : AboveTwo) (b c w : Nat) :
    ∃ u, ∀ n p A, OddBand n b (p*A) → IsPrime p → 17≤p →
      (∀ q, Factor (p*A) q → p≤q) → a (p*A)≤c*modulus (p*A) → u≤p*A →
      SinglePair p A w := by
  obtain ⟨i,hi⟩ := hg.single_avoid b c
  obtain ⟨j,hj⟩ := hg.mixed_spread b
  obtain ⟨k,hk⟩ := hg.large_no_reset b c
  obtain ⟨v,hv⟩ := hg.single_uniform b c w k
  refine ⟨i+j+v,?_⟩
  intro n p A h hp hl hf hm hu
  have hh : p≤k := Nat.le_of_not_gt (fun he=>Nat.not_lt_of_ge hm
    (hk n _ h (fun q hq=>Nat.le_trans (Nat.le_of_lt he) (hf q hq))))
  have hs : SingleSet n b p A :=
    ⟨h,hp,hl,hf,hi n p A h (by omega) hm hp hl hf,hj n _ h (by omega)⟩
  apply Classical.byContradiction
  intro he
  have := hv n p A hs hm hh he
  omega

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.single_threshold
#print axioms A211384Rounding.AboveTwo.single_uniform
#print axioms A211384Rounding.AboveTwo.single_exception
