import A211384Track22FiniteGreedyOriginForeignCredit

/-!
# A large term before the reset forces a multiplier collapse or a common prime power at incomparable indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginSharedForeign (z j b : Nat) :=
  ∃ i t w,OriginForeign z j i ∧ IsPrime t ∧ 0<w ∧ b<t^w ∧
    t^w∣multiplier i ∧ t^w∣multiplier j

def originClashBound (p q z c b : Nat) := c*Nat.lcmUpto b^((q*p*z).log2+1)

def OriginClash (p q z c b s : Nat) :=
  ∃ i x, CornerIndex z i ∧ z/i<originRadius p (s*s) ∧ ¬p∣z/i ∧
    originClashBound p q z c b*faceCredit p q z i<x ∧ x∣multiplier (p*i) ∧
    (∀ r∈(z/i).primeFactors,x∣spanRisePart p z r) ∧
    (c*multiplier (q*p*i)<multiplier (p*i) ∨ OriginSharedForeign (q*p*z) (q*p*i) b)

theorem origin_minor_shared (hj : 0<j) (he : ¬OriginMinor z j (Nat.lcmUpto b)) :
    OriginSharedForeign z j b := by
  unfold OriginMinor at he
  push Not at he
  obtain ⟨i,hi,hh⟩ := he
  obtain ⟨t,w,ht,hw,hb,hd⟩ := origin_prime (Nat.gcd_pos_of_pos_left _ (mul_pos_of_step hj)) hh
  exact ⟨i,t,w,hi,ht,hw,hb,Nat.dvd_trans hd (Nat.gcd_dvd_right ..),
    Nat.dvd_trans hd (Nat.gcd_dvd_left ..)⟩

theorem origin_clash_row (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ho : z.primeFactors.card≤s) (hc : 0<c) (hi : i∈originLayer z (originRadius p s))
    (hh : originClashBound p q z c b*faceCredit p q z i<faceDebit p q z i) :
    OriginClash p q z c b s := by
  have hv := origin_layer_row hz hi
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hj := Nat.mul_pos (Nat.mul_pos hq' hp') hv.1
  have he : 1<faceDebit p q z i := lt_of_le_of_lt (Nat.mul_pos (Nat.mul_pos hc
    (Nat.pow_pos (Nat.lcmUpto_pos _))) (face_credit_pos hp' hq' hv.1)) hh
  have hd := face_debit_charge (q:=q) hp hz hv
  have hu : faceDebit p q z i∣originExtra p z 1 1 i := by
    unfold originExtra residual
    rw [Nat.gcd_one_right,Nat.div_one,originLevelCost,Nat.mul_one]
    apply Nat.dvd_gcd _ hd
    exact Nat.dvd_trans (Nat.gcd_dvd_left ..) (residual_dvd ..)
  refine ⟨i,_,hv,origin_layer_near hp' hz ho hi,?_,hh,hd,?_,?_⟩
  · intro hh
    apply origin_face_distinct hp' hq' hv.1 he
    rw [Nat.mul_assoc]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_trans (Nat.mul_dvd_mul_right hh _)
      (dvd_of_eq hv.complement.2.2))
  · intro r hr
    exact Nat.dvd_trans hu (Nat.dvd_trans (origin_extra_charge hp' hv hr 1 1) (residual_dvd ..))
  exact (origin_face_clash hp hq hz hv (Nat.lcmUpto_pos _) hc hh).imp_right
    (origin_minor_shared hj)

theorem Peak.origin_clash_descent (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p q z+1))
    (hn : ¬Nat.Prime z) (ho : z.primeFactors.card≤s) (hc : 0<c)
    (he : (4*originClashBound p q z c b^originBoxes p s)^4≤a (z-1))
    (hv : ¬OriginClash p q z c b s) : FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  have hb : 0<originClashBound p q z c b := Nat.mul_pos hc (Nat.pow_pos (Nat.lcmUpto_pos _))
  obtain ⟨i,hi,ht⟩ := h.origin_face_jump hz hs hf hh hn ho hb he
  exact hv (origin_clash_row h.pair.left h.pair.right (by omega) ho hc hi ht)

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_clash_descent
