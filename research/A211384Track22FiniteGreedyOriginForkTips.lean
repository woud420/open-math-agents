import A211384Track22FiniteGreedyOriginForkThreat

/-!
# Locating opposite multiplier imbalances at the tip and common descendant
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginImpact (p z b d s i : Nat) :=
  CornerIndex z i ∧ z/i<originRadius p (s*s) ∧ ¬p∣z/i ∧
    d*multiplier (p*p*i)<multiplier (p*i) ∧
    ∃ x,originClashBound p p z d b*faceCredit p p z i<x ∧ x∣multiplier (p*i) ∧
      ∀ r∈(z/i).primeFactors,x∣spanRisePart p z r

theorem origin_impact (hp : IsPrime p) (hz : 0<z) (ho : z.primeFactors.card≤s)
    (hd : 0<d) (hi : i∈originTips p z (originRadius p s) (originClashBound p p z d b))
    (he : ¬OriginForkCollision p z b s (originClashBound p p z d b)) :
    OriginImpact p z b d s i := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hv := Nat.mul_pos hd (Nat.pow_pos (Nat.lcmUpto_pos b) (n:=(p*p*z).log2+1))
  obtain ⟨hi',hj,ht⟩ := origin_hot_row hp' hz hv (Finset.mem_filter.mp hi).1
  have hw : i∈originSpread p z (originRadius p s) (originClashBound p p z d b) (originForkCut p s) :=
    Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_insert_self ..⟩
  have hl' := (origin_face_clash hp hp hz hi' (Nat.lcmUpto_pos _) hd ht).resolve_right
    (fun h'=>he ⟨i,hw,origin_minor_shared (Nat.mul_pos (Nat.mul_pos hp' hp') hi'.1) h'⟩)
  have hx : faceDebit p p z i∣originExtra p z 1 1 i := by
    unfold originExtra residual
    rw [Nat.gcd_one_right,Nat.div_one,originLevelCost,Nat.mul_one]
    apply Nat.dvd_gcd _ (face_debit_charge hp hz hi')
    exact Nat.dvd_trans (Nat.gcd_dvd_left ..) (residual_dvd ..)
  have hn := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
  exact ⟨hi',origin_layer_near hp' hz ho hn,hj,hl',_,ht,face_debit_charge hp hz hi',
    fun _ hr=>Nat.dvd_trans hx (Nat.dvd_trans
      (origin_extra_charge hp' hi' hr 1 1) (residual_dvd ..))⟩

theorem origin_rebound (hp : IsPrime p) (hz : 0<z) (hj : CornerIndex z j)
    (hv : ¬p∣z/j) (he : ¬OriginSharedForeign (p*z) (p*j) b)
    (hc : d*Nat.lcmUpto b^((p*z).log2+1)*faceDebit p p z j<faceCredit p p z j) :
    d*multiplier (p*j)<multiplier (p*p*j) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hm := of_not_not (fun h=>he (origin_minor_shared (Nat.mul_pos hp' hj.1) h))
  have hd := Nat.le_of_dvd (Nat.mul_pos (face_debit_pos hp' hj.1)
    (Nat.pow_pos (Nat.lcmUpto_pos b))) (origin_debit_on_row hp' hz hj (Nat.lcmUpto_pos b) hm hv)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ hd)
  rw [Nat.mul_comm (faceDebit ..),←Nat.mul_assoc]
  exact lt_of_lt_of_le hc (Nat.le_of_dvd (mul_pos_of_step
    (Nat.mul_pos (Nat.mul_pos hp' hp') hj.1)) (face_credit_charge hp hp hz hj))

end A211384Rounding
#print axioms A211384Rounding.origin_impact
#print axioms A211384Rounding.origin_rebound
