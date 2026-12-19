import A211384Track22OffsetLNineChain

/-!
# Bounding the first deletion and the full reset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem AboveTwo.off_nine_head (hg : AboveTwo) (g : NinePlan p k) (b c : Nat) :
    ∃ u, ∀ n x w d l, NineTrial n b p x w → (d::l).Pairwise (· < ·) →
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
    have h₆ := (f.split hd' hy he).1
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

theorem AboveTwo.off_nine_price (hg : AboveTwo) (g : NinePlan p k) (b c : Nat) :
    ∃ w, ∀ n x l w', NineTrial n b p x w' → l.Pairwise (· < ·) →
      (∀ y∈l, FixedEntry p x w' y) → Q p x≤c*fee p l → x<w := by
  have hp := g.lower
  obtain ⟨i,hi⟩ := hg.quotients (by omega : 3≤p) c
  obtain ⟨u,hu⟩ := hg.off_nine_head g b c
  let C := c*a (p*u)
  obtain ⟨j,hj⟩ := hg.quotients (by omega : 3≤p) C
  obtain ⟨v,hv⟩ := hg.off_nine_head g b C
  refine ⟨i+j+u*v+1,?_⟩
  intro n x l w' h ho hl hm
  cases l with
  | nil =>
    rw [fee_nil,Nat.mul_one] at hm
    have : x < i := Nat.lt_of_not_ge fun he => Nat.not_le_of_lt (hi x he) hm
    omega
  | cons d l =>
    have hd := hu n x w' d l h ho hl hm
    obtain ⟨hi',hj'⟩ := List.pairwise_cons.mp ho
    obtain ⟨hd',hk⟩ := List.forall_mem_cons.mp hl
    have he := bounded_transfer (p:=p) (Nat.pos_of_dvd_of_pos hd'.1.dvd h.pos) (Nat.le_of_lt hd)
    rw [fee_cons,←Nat.mul_assoc] at hm
    have hm' : Q p x≤C*fee p l :=
      Nat.le_trans hm (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he))
    cases l with
    | nil =>
      rw [fee_nil,Nat.mul_one] at hm'
      have : x<j := Nat.lt_of_not_ge fun he => Nat.not_le_of_lt (hj x he) hm'
      omega
    | cons y l =>
      have hy := hv n x w' y l h hj' hk hm'
      have := Nat.le_trans (hd'.1.product (hk y (.head _)).1 h.pos (hi' y (.head _)))
        (Nat.mul_le_mul (Nat.le_of_lt hd) (Nat.le_of_lt hy))
      omega



theorem AboveTwo.off_nine_threshold (hg : AboveTwo) (g : NinePlan p k) (b c w : Nat) :
    ∃ u, ∀ n x, NineTrial n b p x w → a (p*x)≤c*modulus (p*x) → x<u := by
  obtain ⟨t,ht⟩ := hg.mixed_length b
  let B := a (p*(100*w*w))+1
  obtain ⟨u,hu⟩ := hg.off_nine_price g b (c*B^t)
  refine ⟨u,?_⟩
  intro n x f hm
  obtain ⟨l,ho,hl⟩ := removals (p:=p) f.pos
  have hh := ht n p x f.toOddBand l ho (fun i hi=>(hl i).mp hi)
  have he := many_filter_head g.prime (Nat.le_refl _) f.pos hl hm hh
    (by unfold B;omega : 0<B) (by unfold B;omega : a (p*(100*w*w))≤B)
  rw [many_fee_reverse] at he
  apply hu n x _ w f (ho.filter _) _ he
  intro d hd
  obtain ⟨hd',hv⟩ := List.mem_filter.mp hd
  exact ⟨(hl d).mp hd',of_decide_eq_true hv⟩

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.off_nine_head
#print axioms A211384Rounding.AboveTwo.off_nine_price
#print axioms A211384Rounding.AboveTwo.off_nine_threshold
