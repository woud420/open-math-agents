import A211384Track22FourBoundOneTwinChain

/-!
# A uniform bound in the range admitting the fifth-power estimate
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem AboveTwo.twin_price (hg : AboveTwo) (hh : 17≤p) (g : TwinRate p k)
    (b c : Nat) :
    ∃ u, ∀ n A t l, SingleTwin n b p A t → l.Pairwise (· < ·) →
      (∀ i∈l, Removed p A i ∧ t≤i) → Q p A≤c*fee p l → A<u := by
  obtain ⟨i,hi⟩ := hg.quotients (by omega : 3≤p) c
  obtain ⟨u,hu⟩ := hg.twin_head g b c
  let C := c*a (p*u)
  obtain ⟨j,hj⟩ := hg.quotients (by omega : 3≤p) C
  obtain ⟨v,hv⟩ := hg.twin_head g b C
  refine ⟨i+j+u*v+1,?_⟩
  intro n A t l h ho ha hf
  cases l with
  | nil =>
    rw [fee_nil,Nat.mul_one] at hf
    have : A<i := Nat.lt_of_not_ge fun he => Nat.not_le_of_lt (hi A he) hf
    omega
  | cons d l =>
    have hd := hu n A t d l h (ha _ (.head _)).2 ho (fun i hi=>(ha i hi).1) hf
    obtain ⟨hi',hj'⟩ := List.pairwise_cons.mp ho
    obtain ⟨hd',hk⟩ := List.forall_mem_cons.mp ha
    have he := bounded_transfer (p:=p) (Nat.pos_of_dvd_of_pos hd'.1.dvd h.pos) (Nat.le_of_lt hd)
    rw [fee_cons,←Nat.mul_assoc] at hf
    have hm' : Q p A≤C*fee p l :=
      Nat.le_trans hf (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he))
    cases l with
    | nil =>
      rw [fee_nil,Nat.mul_one] at hm'
      have : A<j := Nat.lt_of_not_ge fun he => Nat.not_le_of_lt (hj A he) hm'
      omega
    | cons y l =>
      have hy := hv n A t y l h (hk _ (.head _)).2 hj' (fun i hi=>(hk i hi).1) hm'
      have := Nat.le_trans (hd'.1.product (hk y (.head _)).1 h.pos (hi' y (.head _)))
        (Nat.mul_le_mul (Nat.le_of_lt hd) (Nat.le_of_lt hy))
      omega


theorem AboveTwo.twin_threshold (hg : AboveTwo) (hp : IsPrime p) (hh : 17≤p) (g : TwinRate p k) (b c w : Nat) :
    ∃ u, ∀ n A, SingleTwin n b p A w → a (p*A)≤c*modulus (p*A) → A<u := by
  obtain ⟨t,ht⟩ := hg.mixed_length b
  let B := a (p*w)+1
  obtain ⟨u,hu⟩ := hg.twin_price hh g b (c*B^t)
  refine ⟨u,?_⟩
  intro n A f hm
  obtain ⟨l,ho,hl⟩ := removals (p:=p) f.pos
  have hh := ht n p A f.toOddBand l ho (fun i hi=>(hl i).mp hi)
  have he := many_filter_head hp (Nat.le_refl _) f.pos hl hm hh
    (by unfold B;omega : 0<B) (by unfold B;omega : a (p*w)≤B)
  rw [many_fee_reverse] at he
  apply hu n A w _ f (ho.filter _) _ he
  intro d hd
  obtain ⟨hd',hv⟩ := List.mem_filter.mp hd
  exact ⟨(hl d).mp hd',of_decide_eq_true hv⟩

theorem AboveTwo.twin_uniform (hg : AboveTwo) (b c w k : Nat) :
    ∃ u, ∀ n p A, SingleTwin n b p A w → a (p*A)≤c*modulus (p*A) → p≤k → (∃ m, TwinRate p m) → p*A<u := by
  induction k with
  | zero => exact ⟨0,fun _ _ _ h _ he=>by have := h.lo;omega⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ := ih
    by_cases he : IsPrime (k+1) ∧ 17≤k+1 ∧ ∃ m, TwinRate (k+1) m
    · obtain ⟨m,g⟩ := he.2.2
      obtain ⟨u,hu⟩ := hg.twin_threshold he.1 he.2.1 g b c w
      refine ⟨v+(k+1)*u+1,?_⟩
      intro n p A h hm hp hg'
      by_cases hl : p≤k
      · have := hv n p A h hm hl hg'
        omega
      rw [show p=k+1 by omega] at h hm ⊢
      have := Nat.mul_le_mul_left (k+1) (Nat.le_of_lt (hu n A h hm))
      omega
    refine ⟨v,?_⟩
    intro n p A h hm hp hg'
    apply hv n p A h hm _ hg'
    exact Nat.le_of_not_gt (fun ha=>he (by rw [←show p=k+1 by omega];exact ⟨h.prime,h.lo,hg'⟩))

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.twin_price
#print axioms A211384Rounding.AboveTwo.twin_threshold
#print axioms A211384Rounding.AboveTwo.twin_uniform
