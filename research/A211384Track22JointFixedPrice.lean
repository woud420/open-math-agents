import A211384Track22JointFixedHead

/-!
# Bounding a reset using all sufficiently large deletion quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.fixed_price (hg : AboveTwo) (g : FixedPlan p k) (b c : Nat) :
    ∃ w, ∀ n x l w', FixedTrial n b p x w' → l.Pairwise (· < ·) →
      (∀ y∈l, FixedEntry p x w' y) → Q p x≤c*fee p l → x<w := by
  have hp := g.lower
  obtain ⟨i,hi⟩ := hg.quotients (by omega : 3≤p) c
  obtain ⟨u,hu⟩ := hg.fixed_head g b c
  let C := c*a (p*u)
  obtain ⟨j,hj⟩ := hg.quotients (by omega : 3≤p) C
  obtain ⟨v,hv⟩ := hg.fixed_head g b C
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



theorem AboveTwo.fixed_threshold (hg : AboveTwo) (g : FixedPlan p k) (b c w : Nat) :
    ∃ u, ∀ n x, FixedTrial n b p x w → a (p*x)≤c*modulus (p*x) → x<u := by
  obtain ⟨t,ht⟩ := hg.mixed_length b
  let B := a (p*(100*w*w))+1
  obtain ⟨u,hu⟩ := hg.fixed_price g b (c*B^t)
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
#print axioms A211384Rounding.AboveTwo.fixed_price
#print axioms A211384Rounding.AboveTwo.fixed_threshold
