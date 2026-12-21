import A211384Track22FiniteJointLossMildDuoRange

/-!
# The squared product covers both binary quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem JointOrbit.duo_ready (o : JointOrbit (5*x) 5 7 11 13 17 19)
    (hx : 0<x) (hm : a (5*x)=modulus (5*x)) (ha : a (2*(5*x))=modulus (2*(5*x)))
    (h : Prior n) (hn : 5*x≤n) (hd : JointDuoRange x i j) (hi : 0< i) (hj : 0<j) :
    (256*a (2*(5*x)))^2*(Q 2 i*Q 2 j)≤a (5*x-1)^7 := by
  obtain ⟨hr,hs,ht,hu,hv⟩ := o.mild_fold_rows hx
  have hp := Nat.mul_pos (Nat.mul_pos (lt_of_lt_of_le (by decide : 0<8) hr.large)
    (lt_of_lt_of_le (by decide : 0<8) hs.large)) (lt_of_lt_of_le (by decide : 0<8) ht.large)
  have h₁ : 256≤jointFoldBase x 17*jointFoldBase x 19 :=
    Nat.mul_le_mul (le_trans (by decide +kernel : 16≤a 20)
      (term_mono (by have := hu.high;omega : 20≤2*(x/17))))
      (le_trans (by decide +kernel : 16≤a 20)
      (term_mono (by have := hv.high;omega : 20≤2*(x/19))))
  have h₂ := (le_trans (Nat.mul_le_mul_right (a (2*(5*x))) h₁)
    (le_of_eq (Nat.mul_comm ..)))
  have h₃ := le_trans (Nat.mul_le_mul_right (jointFoldBase x 7*jointFoldBase x 11*jointFoldBase x 13) h₂)
    (le_trans (le_of_eq (by ac_rfl)) (o.mild_fold_prod hx hm ha))
  have h₄ := h.joint_duo_total hn (Nat.mul_div_cancel' hr.dvd)
    (Nat.mul_div_cancel' hs.dvd) (Nat.mul_div_cancel' ht.dvd) (Nat.mul_div_cancel' hu.dvd)
    (Nat.mul_div_cancel' hv.dvd) hv.high hd
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (n:=2) hp)
    (positive hi)) (positive hj))
  have h₅ := le_trans (Nat.mul_le_mul_right (a (2*j))
    (Nat.mul_le_mul_right (a (2*i)) (Nat.pow_le_pow_left h₃ 2))) h₄
  rw [←quot 2 i,←quot 2 j] at h₅
  exact le_trans (le_of_eq (by ring)) (le_trans h₅ (le_of_eq (by unfold jointFoldBase;ring)))

theorem Peak.joint_duo_paid (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z)
    (hd : JointDuoRange (z/5) i j) (hi : 0< i) (hj : 0<j) :
    (256*a (2*z))^2*(Q 2 i*Q 2 j)≤a (z-1)^7 := by
  have he := h.joint_fold_support hz hs hf hh ho hc h₅
  obtain ⟨x,rfl⟩ := h₅
  have o : JointOrbit (5*x) 5 7 11 13 17 19 := by
    constructor <;> first | exact he | rw [he];decide | decide
  have hq := h.pair.right.large
  obtain ⟨hm,ha,_⟩ := h.step_resets (by omega) (by omega) hs hf
  rw [Nat.mul_div_cancel_left _ (by decide : 0<5)] at hd
  exact o.duo_ready (by omega) hm ha h.before (Nat.le_mul_of_pos_left _ (by omega)) hd hi hj

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_duo_paid
