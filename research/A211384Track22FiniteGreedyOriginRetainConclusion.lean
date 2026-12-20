import A211384Track22FiniteGreedyOriginRetainFlip

/-!
# One multiplier ratio in each direction and two small prime deletions at the gain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginDrop (p z b d s : Nat) :=
  ∃ i x, CornerIndex z i ∧ z/i<originRadius p (s*s) ∧ ¬p∣z/i ∧
    originClashBound p p z d b*faceCredit p p z i<x ∧ x∣multiplier (p*i) ∧
    (∀ r∈(z/i).primeFactors,x∣spanRisePart p z r) ∧
    d*multiplier (p*p*i)<multiplier (p*i)

theorem origin_gain_pays (hp : 1<p) (hs : 2≤s) (hd : 0<d) (z b : Nat) :
    4*originClashBound p p z d b^originBoxes p s≤originExcursionPrice p z b d s := by
  let k := originRepeatedCut p s
  have hb := Nat.lcmUpto_pos b
  have hk := lt_of_lt_of_le (origin_radius_large (Nat.zero_lt_of_lt hp)
    (by omega : 0<s)) (origin_cut_le p hs)
  have hv : (originRadius p s).log2≤k.log2 :=
    (Nat.le_log2 (by unfold k;omega)).mpr (le_trans
      (Nat.log2_self_le (Nat.ne_of_gt (Nat.zero_lt_of_lt
        (origin_radius_large (Nat.zero_lt_of_lt hp) (by omega : 0<s))))) (origin_cut_le p hs))
  have hw : originBoxes p s≤originLocalCount k s :=
    le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right hv 1) s) (Nat.le_succ _)
  have hu : originClashBound p p z d b≤
      Nat.lcmUpto b^((p*p*z).log2+1)*(d*Nat.lcmUpto b^((p*z).log2+1)) := by
    rw [originClashBound,Nat.mul_comm d]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos hb))
  apply Nat.mul_le_mul_left
  have hh := Nat.pow_le_pow_right (Nat.mul_pos hd
    (Nat.pow_pos hb (n:=((p*p*z).log2+1)))) hw
  apply le_trans hh
  apply le_trans (Nat.pow_le_pow_left hu _)
  rw [Nat.mul_pow]
  exact Nat.le_self_pow (by omega) _

theorem Peak.origin_drop_gain (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (hn : ¬Nat.Prime z)
    (ho : z.primeFactors.card≤s) (hs' : 2≤s) (hd : 0<d)
    (he : originExcursionPrice p z b d s^4≤a (z-1)) :
    OriginCollisionEither p z b s ∨
      (OriginDrop p z b d s ∧ OriginExcursion p z d (originRepeatedCut p s) s) := by
  rcases h.origin_excursion hz hs hf hh hn ho hs' hd he with hu|hu
  · exact .inl hu
  have hp := h.pair.left.large
  have hb : 0<originClashBound p p z d b := Nat.mul_pos hd (Nat.pow_pos (Nat.lcmUpto_pos _))
  have hl := le_trans (Nat.pow_le_pow_left (origin_gain_pays hp hs' hd z b) 4) he
  obtain ⟨i,hi,ht⟩ := h.origin_face_jump hz hs hf hh hn ho hb hl

  by_cases ht' : OriginCollisionEither p z b s
  · exact .inl ht'
  have hp' := Nat.zero_lt_of_lt hp
  have hi' := origin_layer_row (by omega) hi
  have hj : ¬p∣z/i := by
    intro h'
    have he' := lt_of_le_of_lt (Nat.mul_pos hb (face_credit_pos hp' hp' hi'.1)) ht
    apply origin_face_distinct hp' hp' hi'.1 he'
    rw [Nat.mul_assoc]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_trans (Nat.mul_dvd_mul_right h' _)
      (dvd_of_eq hi'.complement.2.2))
  obtain ⟨u,hu',hv⟩ := origin_cap_above (by omega) hi' hj
  have hw : i∈originSheets p z (originRepeatedCut p s) := Finset.mem_biUnion.mpr
    ⟨u,hu',origin_layer_target (by omega) hi ((origin_caps_iff (by omega)).mp hu').1.1 hv
      (origin_cut_le p hs')⟩
  have hl' := (origin_face_clash h.pair.left h.pair.left (by omega) hi'
    (Nat.lcmUpto_pos _) hd ht).resolve_right
    (fun h'=>ht' (.inl ⟨i,hw,origin_minor_shared
      (Nat.mul_pos (Nat.mul_pos hp' hp') hi'.1) h'⟩))
  have hx : faceDebit p p z i∣originExtra p z 1 1 i := by
    unfold originExtra residual
    rw [Nat.gcd_one_right,Nat.div_one,originLevelCost,Nat.mul_one]
    apply Nat.dvd_gcd _ (face_debit_charge h.pair.left (by omega) hi')
    exact Nat.dvd_trans (Nat.gcd_dvd_left ..) (residual_dvd ..)
  exact .inr ⟨⟨i,_,hi',origin_layer_near hp' (by omega) ho hi,hj,ht,
    face_debit_charge h.pair.left (by omega) hi',
    fun _ hr=>Nat.dvd_trans hx (Nat.dvd_trans
      (origin_extra_charge hp' hi' hr 1 1) (residual_dvd ..)),hl'⟩,hu⟩

theorem Peak.origin_drop_gain_descent (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (hn : ¬Nat.Prime z)
    (ho : z.primeFactors.card≤s) (hs' : 2≤s) (hd : 0<d)
    (he : originExcursionPrice p z b d s^4≤a (z-1))
    (hm : ¬OriginCollisionEither p z b s)
    (hl : OriginDrop p z b d s → ¬OriginExcursion p z d (originRepeatedCut p s) s) :
    FailedComposite p p z ∧ Earlier (p*p*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  obtain ⟨hu,hv⟩ := (h.origin_drop_gain hz hs hf hh hn ho hs' hd he).resolve_left hm
  exact hl hu hv

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_drop_gain_descent
