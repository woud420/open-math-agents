import A211384Track22FiniteJointLossMildMargin

/-!
# Retaining a term beyond every large prime deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem JointOrbit.margin_ready (o : JointOrbit (5*x) 5 7 11 13 17 19)
    (hx : 0<x) (hm : a (5*x)=modulus (5*x)) (ha : a (2*(5*x))=modulus (2*(5*x)))
    (h : Prior n) (hn : 5*x≤n) (hd : 17*d≤7*(5*x)) (hd' : 0<d) :
    (64*a (2*(5*x)))^3*a d≤a (5*x-1)^10 := by
  obtain ⟨hr,hs,ht,hu,hv⟩ := o.mild_fold_rows hx
  have hp := Nat.mul_pos (Nat.mul_pos (lt_of_lt_of_le (by decide : 0<8) hr.large)
    (lt_of_lt_of_le (by decide : 0<8) hs.large)) (lt_of_lt_of_le (by decide : 0<8) ht.large)
  have h₁ : 64≤jointFoldBase x 17*jointFoldBase x 19 :=
    Nat.mul_le_mul hu.large hv.large
  have h₂ := (le_trans (Nat.mul_le_mul_right (a (2*(5*x))) h₁)
    (le_of_eq (Nat.mul_comm ..)))
  have h₃ := le_trans (Nat.mul_le_mul_right (jointFoldBase x 7*jointFoldBase x 11*jointFoldBase x 13) h₂)
    (le_trans (le_of_eq (by ac_rfl)) (o.mild_fold_prod hx hm ha))
  have h₄ := h.joint_margin_mul hn (Nat.mul_div_cancel' hr.dvd)
    (Nat.mul_div_cancel' hs.dvd) (Nat.mul_div_cancel' ht.dvd) (Nat.mul_div_cancel' hu.dvd)
    (Nat.mul_div_cancel' hv.dvd) hv.high hd hd'
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=3) hp)
  rw [Nat.mul_right_comm,←Nat.mul_pow]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₃ 3)) h₄

theorem Peak.joint_margin_paid (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z)
    (hd : 17*d≤7*z) (hd' : 0<d) :
    (64*a (2*z))^3*a d≤a (z-1)^10 := by
  have he := h.joint_fold_support hz hs hf hh ho hc h₅
  obtain ⟨x,rfl⟩ := h₅
  have o : JointOrbit (5*x) 5 7 11 13 17 19 := by
    constructor <;> first | exact he | rw [he];decide | decide
  have hq := h.pair.right.large
  obtain ⟨hm,ha,_⟩ := h.step_resets (by omega) (by omega) hs hf
  exact o.margin_ready (by omega) hm ha h.before (Nat.le_mul_of_pos_left _ (by omega)) hd hd'

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_margin_paid
