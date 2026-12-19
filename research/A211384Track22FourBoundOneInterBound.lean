import A211384Track22FourBoundOneInterFour

/-!
# Uniform bound in the absence of a second interior residue-two prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem AboveTwo.inter_head (hg : AboveTwo) (hp : IsPrime p) (hh : 31≤p) (hz : p%3=2) (b c : Nat) :
    ∃ u, ∀ n A t d l, SingleInter n b p A t → t≤d → (d::l).Pairwise (· < ·) →
      (∀ i∈d::l, Removed p A i) → (∀ z, l=[z] → (p*d)%3=1 ∨ (p*z)%3=1) →
      Q p A≤c*fee p (d::l) → d<u := by
  obtain ⟨k,j,m,g,rate⟩ := inter_rate hp hh hz
  obtain ⟨i,hi⟩ := hg.mixed_length b
  let B := (b^(14*m))^i*(b^(2*m+1)*c)
  obtain ⟨u,hu⟩ := hg.triples.isolated (B+b)
  refine ⟨2*u,?_⟩
  intro n A t d l f ht ho hl hv hm
  have hr := f.large
  have hd := hl d (.head _)
  have h₀ := f.top hd (by omega)
  have h₁ := Nat.mul_le_mul_right d hh

  have hj := hi n p A f.toOddBand _ ho hl
  rw [List.length_cons] at hj
  obtain ⟨hc,_,hn⟩ := f.part_pair hd.dvd (by omega)
  have he := Nat.le_mul_of_pos_left d (by omega : 0<p)
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide) (by omega : 0<d)) hc
  have hs := f.start g rate ht ho hl hv
  have h₂ := Nat.le_trans hs (Nat.mul_le_mul
    (Nat.pow_le_pow_right (Nat.pow_pos hb) hj) (Nat.mul_le_mul_left _
      hm))
  rw [←Nat.mul_assoc (b^(2*m+1)),←Nat.mul_assoc] at h₂
  have h₃ : halfQ d≤B := Nat.le_of_mul_le_mul_right h₂ (fee_pos (by omega) f.pos hl)
  unfold halfQ at h₃
  apply Nat.lt_of_not_ge
  intro h
  exact hu n ((d+1)/2) d f.before (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)


theorem AboveTwo.inter_price (hg : AboveTwo) (hp : IsPrime p) (hh : 31≤p) (hz : p%3=2)
    (b c : Nat) :
    ∃ u, ∀ n A t l, SingleInter n b p A t → l.Pairwise (· < ·) →
      (∀ i∈l, Removed p A i ∧ t≤i) →
      (∀ d z, l=[d,z] → (p*d)%3=1 ∨ (p*z)%3=1) → Q p A≤c*fee p l → A<u := by
  obtain ⟨i,hi⟩ := hg.quotients (by omega : 3≤p) c
  obtain ⟨u,hu⟩ := hg.inter_head hp hh hz b c
  let C := c*a (p*u)
  obtain ⟨j,hj⟩ := hg.quotients (by omega : 3≤p) C
  obtain ⟨v,hv⟩ := hg.inter_head hp hh hz b C
  refine ⟨i+j+u*v+1,?_⟩
  intro n A t l h ho ha hq hf
  cases l with
  | nil =>
    rw [fee_nil,Nat.mul_one] at hf
    have : A<i := Nat.lt_of_not_ge fun he => Nat.not_le_of_lt (hi A he) hf
    omega
  | cons d l =>
    have hd := hu n A t d l h (ha _ (.head _)).2 ho (fun i hi=>(ha i hi).1) (fun z he=>hq d z (by rw [he])) hf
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
      have hy := hv n A t y l h (hk _ (.head _)).2 hj' (fun i hi=>(hk i hi).1) (by
        intro z hz
        subst l
        exact h.later d y z hd'.1 (hk _ (.head _)).1 (hk _ (by simp)).1
          (hi' _ (.head _)) ((List.pairwise_cons.mp hj').1 z (.head _))) hm'
      have := Nat.le_trans (hd'.1.product (hk y (.head _)).1 h.pos (hi' y (.head _)))
        (Nat.mul_le_mul (Nat.le_of_lt hd) (Nat.le_of_lt hy))
      omega


theorem AboveTwo.inter_threshold (hg : AboveTwo) (hp : IsPrime p) (hh : 31≤p) (hz : p%3=2) (b c w : Nat) :
    ∃ u, ∀ n A, SingleInter n b p A w → InterFour p A → a (p*A)≤c*modulus (p*A) → A<u := by
  obtain ⟨t,ht⟩ := hg.mixed_length b
  let B := a (p*w)+1
  obtain ⟨u,hu⟩ := hg.inter_price hp hh hz b (c*B^t)
  refine ⟨u,?_⟩
  intro n A f hq hm
  obtain ⟨l,ho,hl⟩ := removals (p:=p) f.pos
  have hh := ht n p A f.toOddBand l ho (fun i hi=>(hl i).mp hi)
  have he := many_filter_head hp (Nat.le_refl _) f.pos hl hm hh
    (by unfold B;omega : 0<B) (by unfold B;omega : a (p*w)≤B)
  rw [many_fee_reverse] at he
  refine hu n A w _ f (ho.filter _) ?_ ?_ he
  · intro d hd
    obtain ⟨hd',hv⟩ := List.mem_filter.mp hd
    exact ⟨(hl d).mp hd',of_decide_eq_true hv⟩
  exact f.two hq hl ho

theorem AboveTwo.inter_uniform (hg : AboveTwo) (b c w k : Nat) :
    ∃ u, ∀ n p A, SingleInter n b p A w → InterFour p A → a (p*A)≤c*modulus (p*A) → p≤k → (31≤p ∧ p%3=2) → p*A<u := by
  induction k with
  | zero => exact ⟨0,fun _ _ _ h _ _ he=>by have := h.lo;omega⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ := ih
    by_cases he : IsPrime (k+1) ∧ (31≤k+1 ∧ (k+1)%3=2)
    · obtain ⟨u,hu⟩ := hg.inter_threshold he.1 he.2.1 he.2.2 b c w
      refine ⟨v+(k+1)*u+1,?_⟩
      intro n p A h hq hm hp hl'
      by_cases hl : p≤k
      · have := hv n p A h hq hm hl hl'
        omega
      rw [show p=k+1 by omega] at h hq hm ⊢
      have := Nat.mul_le_mul_left (k+1) (Nat.le_of_lt (hu n A h hq hm))
      omega
    refine ⟨v,?_⟩
    intro n p A h hq hm hp hl'
    apply hv n p A h hq hm _ hl'
    exact Nat.le_of_not_gt (fun ha=>he (by rw [←show p=k+1 by omega];exact ⟨h.prime,hl'⟩))

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.inter_head
#print axioms A211384Rounding.AboveTwo.inter_price
#print axioms A211384Rounding.AboveTwo.inter_threshold
#print axioms A211384Rounding.AboveTwo.inter_uniform
