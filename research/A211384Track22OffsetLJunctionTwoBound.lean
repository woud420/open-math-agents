import A211384Track22OffsetLJunctionTwoRun
import A211384Track22JointFixedColorPack

/-!
# A bound on all jumps having a prescribed least prime congruent to two
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem AboveTwo.junction_two_head (hg : AboveTwo) (_hp : IsPrime p) (hh : 73≤p) (b c : Nat) :
    ∃ u, ∀ n A t d l, SingleBaseTwo n b p A t → InterColor (p*A) → 100*p*t*t≤d → (d::l).Pairwise (· < ·) →
      (∀ i∈d::l, Removed p A i) → Q p A≤c*fee p (d::l) → d<u := by
  obtain ⟨j,hj,hj'⟩ := junction_window hh
  obtain ⟨i,hi⟩ := hg.mixed_length b
  let B := (b^(4*(j+2)))^i*(b^3*c)
  obtain ⟨u,hu⟩ := hg.triples.isolated (b*B+b)
  refine ⟨2*u,?_⟩
  intro n A t d l f hi₀ ht ho hl hm
  have hr := f.large
  have h₀ := Nat.le_mul_of_pos_left t (by omega : 0<100*p)
  have h₁ := Nat.le_mul_of_pos_left t (by omega : 0<100*p*t)
  have hd := hl d (.head _)
  have h₂ := f.top hd (by omega)
  have ho' := hi n p A f.toOddBand _ ho hl
  rw [List.length_cons] at ho'
  obtain ⟨_,hc,hn⟩ := f.part_pair hd.dvd (by omega)
  have he := Nat.le_mul_of_pos_left d (by omega : 0<p)
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide) (by omega : 0<p*d)) hc
  have hv := f.before.junction_pack hh (by omega : 10000≤A) f.low.2.1
    (f.cancel (by omega)).2.2 f.low.2.2 hj
  have h₃ := Nat.le_trans (f.junction_run hi₀ ht ho hl hj') (Nat.mul_le_mul
    (Nat.pow_le_pow_right (Nat.pow_pos hb) ho')
    (Nat.le_trans hv (Nat.mul_le_mul_left _ hm)))
  rw [←Nat.mul_assoc _ c,←Nat.mul_assoc] at h₃
  have h₄ : thirdQ (p*d)^(j+2)≤B := Nat.le_of_mul_le_mul_right h₃ (fee_pos (by omega) f.pos hl)
  have h₅ := Nat.le_trans (off_junction_half (by omega) hc)
    (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_self_pow (by omega : j+2≠0) _) h₄))
  unfold halfQ at h₅
  apply Nat.lt_of_not_ge
  intro h
  exact hu n ((p*d+1)/2) (p*d) f.before (by omega) (by omega) (by omega) hn (by omega) (by omega)

theorem AboveTwo.junction_two_price (hg : AboveTwo) (hp : IsPrime p) (hh : 73≤p)
    (b c : Nat) :
    ∃ u, ∀ n A t l, SingleBaseTwo n b p A t → InterColor (p*A) → l.Pairwise (· < ·) →
      (∀ i∈l, Removed p A i ∧ 100*p*t*t≤ i) → Q p A≤c*fee p l → A<u := by
  obtain ⟨i,hi⟩ := hg.quotients (by omega : 3≤p) c
  obtain ⟨u,hu⟩ := hg.junction_two_head hp hh b c
  let C := c*a (p*u)
  obtain ⟨j,hj⟩ := hg.quotients (by omega : 3≤p) C
  obtain ⟨v,hv⟩ := hg.junction_two_head hp hh b C
  refine ⟨i+j+u*v+1,?_⟩
  intro n A t l h hi₀ ho ha hf
  cases l with
  | nil =>
    rw [fee_nil,Nat.mul_one] at hf
    have : A< i := Nat.lt_of_not_ge fun he => Nat.not_le_of_lt (hi A he) hf
    omega
  | cons d l =>
    have hd := hu n A t d l h hi₀ (ha _ (.head _)).2 ho (fun i hi=>(ha i hi).1) hf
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
      have hy := hv n A t y l h hi₀ (hk _ (.head _)).2 hj' (fun i hi=>(hk i hi).1) hm'
      have := Nat.le_trans (hd'.1.product (hk y (.head _)).1 h.pos (hi' y (.head _)))
        (Nat.mul_le_mul (Nat.le_of_lt hd) (Nat.le_of_lt hy))
      omega


theorem AboveTwo.junction_two_threshold (hg : AboveTwo) (hp : IsPrime p) (hh : 73≤p) (b c w : Nat) :
    ∃ u, ∀ n A, SingleBaseTwo n b p A w → InterColor (p*A) → a (p*A)≤c*modulus (p*A) → A<u := by
  obtain ⟨t,ht⟩ := hg.mixed_length b
  let B := a (p*(100*p*w*w))+1
  obtain ⟨u,hu⟩ := hg.junction_two_price hp hh b (c*B^t)
  refine ⟨u,?_⟩
  intro n A f hi₀ hm
  obtain ⟨l,ho,hl⟩ := removals (p:=p) f.pos
  have hh := ht n p A f.toOddBand l ho (fun i hi=>(hl i).mp hi)
  have he := many_filter_head hp (Nat.le_refl _) f.pos hl hm hh
    (by unfold B;omega : 0<B) (by unfold B;omega : a (p*(100*p*w*w))≤B)
  rw [many_fee_reverse] at he
  apply hu n A w _ f hi₀ (ho.filter _) _ he
  intro d hd
  obtain ⟨hd',hv⟩ := List.mem_filter.mp hd
  exact ⟨(hl d).mp hd',of_decide_eq_true hv⟩

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.junction_two_head
#print axioms A211384Rounding.AboveTwo.junction_two_price
#print axioms A211384Rounding.AboveTwo.junction_two_threshold
