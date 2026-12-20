import A211384Track22CofaceFive
import A211384Track22Placement

/-!
# Charging a binary quotient to an odd multiple below the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem back_odd_fit (hr : IsPrime r) (hi : 1<i) (hl : 11≤r)
    (hu : 5*x≤2*(r*i)+2) (hd : 2*(r*i)<5*x) :
    ∃ k, 0<k ∧ ¬2∣k ∧ 2*x≤3*(k*i) ∧ k*i<x := by
  have ho := odd_prime_not_even hr (by omega)
  have hw : r≠15 := by rintro rfl;have := hr.factors 3 (by decide);omega
  by_cases he : r=11
  · subst r
    exact ⟨3,by decide,by decide,by omega,by omega⟩
  by_cases he : r=13
  · subst r
    exact ⟨5,by decide,by decide,by omega,by omega⟩
  have hv := Nat.mul_le_mul_right i (show 17≤r by omega)
  obtain ⟨k,hk,hb,hc,ht⟩ := odd_above (by omega : 0<i) (by omega : 0<(2*x+2)/3)
  exact ⟨k,hk,hb,by omega,by omega⟩

theorem Prior.back_binary_price (h : Prior n) (hx : 14≤x)
    (hn : 5*(2*x)≤n) (ha : TallJump 5 (2*x))
    (hr : IsPrime r) (hi : 1<i) (hl : 11≤r)
    (hu : 5*x≤2*(r*i)+2) (hd : 2*(r*i)<5*x) :
    Q 2 i*a (r*i)<7*K 5 (2*x) := by
  obtain ⟨k,hk,hb,hc,ht⟩ := back_odd_fit hr hi hl hu hd
  let b := (2*x+2)/3
  have he := h.tall_offset fivePrime (by omega : 1<2*x) hn ha
    (by unfold b;omega : 1<b) (by decide : 0<4) (by decide : 0<3)
    (.inr (by decide)) (by unfold b;omega) (by unfold b;omega)
  have hf : Q 2 i*a b≤a (2*x-1) := by
    apply Nat.le_trans (Nat.mul_le_mul
      (h.row (by decide : 0<2) hk hi (.inr hb) (by omega))
      (term_mono (show b≤k*i by unfold b;omega)))
    rw [quot]
    exact term_mono (by omega)
  apply Nat.lt_of_mul_lt_mul_right (a:=a b)
  rw [Nat.mul_right_comm]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul hf (term_mono (by unfold b;omega : r*i≤4*b))) he

end A211384Rounding
#print axioms A211384Rounding.back_odd_fit
#print axioms A211384Rounding.Prior.back_binary_price
