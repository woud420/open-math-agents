import A211384Track22FiniteGreedyOriginForkRoot

/-!
# The intersections are among descendants of genuine losses
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginInnerTip (p z c k s d : Nat) :=
  ∃ i∈originTips p z (originRadius p s) d,∃ u∈originTips p z (originRadius p s) d,i≠u ∧ ∃ j∈originLocal p i k,
    j∈originLocal p u k ∧ c*faceDebit p p z j<faceCredit p p z j

theorem Peak.origin_tip_max (h : Peak p p z) (hd : 0<d)
    (ho : z.primeFactors.card≤s) :
    ∃ w,0<w ∧ w^(4*originBoxes p s)≤a (z-1) ∧ ∀ i∈originTips p z (originRadius p s) d,
      originSidePurse p i (originCurrent p (s*(4*originBoxes p s)))≤w := by
  have hz := Nat.zero_lt_of_lt h.base
  have hp' := Nat.zero_lt_of_lt h.pair.left.large
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos hp' hp')
  rcases (originTips p z (originRadius p s) d).eq_empty_or_nonempty with he|he
  · refine ⟨1,by decide,?_,?_⟩
    · rw [one_pow];exact positive (by have := h.base;omega)
    simp only [he,Finset.notMem_empty,IsEmpty.forall_iff,implies_true]
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image _ (fun i=>
    originSidePurse p i (originCurrent p (s*(4*originBoxes p s)))) he
  have hi' := (origin_hot_row hp' hz hd (Finset.mem_filter.mp hi).1).1
  exact ⟨_,origin_side_purse_pos hp' hi'.1 _,h.before.origin_side_purse
    h.pair.left h.base hn hi' ho (4*originBoxes p s),hm⟩

theorem Peak.origin_tip_pay (h : Peak p p z)
    (hn : originRadius p (s*s)≤z) (hd : 0<d)
    (ho : z.primeFactors.card≤s) (hb : 0<b) (hc : 0<c)
    (hm : ∀ j∈originSpread p z (originRadius p s) d k,OriginMinor (p*p*z) (p*p*j) b)
    (he : ¬OriginInnerTip p z c k s d) (hw : 0<w)
    (ht : ∀ i∈originTips p z (originRadius p s) d,originSidePurse p i k≤w) :
    OriginRatio (faceDebit p p z) (faceCredit p p z) (originSpread p z (originRadius p s) d k)
      ((w*originLocalFee p z b k s*c^originLocalCount k s)^originBoxes p s) := by
  have hz := Nat.zero_lt_of_lt h.base
  have hp' := Nat.zero_lt_of_lt h.pair.left.large
  have hl : ∀ i∈originTips p z (originRadius p s) d, OriginRatio (faceDebit p p z) (faceCredit p p z)
      (originLocal p i k) (w*originLocalFee p z b k s) := by
    intro i hi
    have hv : ∀ j∈originLocal p i k,OriginMinor (p*p*z) (p*p*j) b :=
      fun j hj=>hm _ (Finset.mem_biUnion.mpr ⟨i,hi,hj⟩)
    exact le_trans (h.origin_tip_ratio ho hd hi (origin_tip_large hp' hz ho hn hi) hb hv)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (ht i hi)))
  have hh : ∀ i∈originTips p z (originRadius p s) d,∀ u∈originTips p z (originRadius p s) d, i≠u →
      ∀ j∈originLocal p i k,j∈originLocal p u k → faceCredit p p z j≤c*faceDebit p p z j :=
    fun i hi u hu h₀ j hj h₁=>Nat.le_of_not_lt (fun h=>he ⟨i,hi,u,hu,h₀,j,hj,h₁,h⟩)
  have h₀ := origin_ratio_many
    (fun _ hi _ hj=>face_debit_pos hp' (origin_spread_row h.pair.left hz hd hi hj).1.1)
    (fun _ hi _ hj=>face_credit_pos hp' hp' (origin_spread_row h.pair.left hz hd hi hj).1.1)
    hl (fun _ hi=>origin_local_count hz (origin_hot_row hp' hz hd (Finset.mem_filter.mp hi).1).1 ho p k) hh hc
  exact le_trans h₀ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (Nat.mul_pos (Nat.mul_pos hw (Nat.pow_pos (Nat.pow_pos hb))) (Nat.pow_pos hc))
    (origin_tip_count hz ho p (originRadius p s) d)))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_tip_pay
#print axioms A211384Rounding.Peak.origin_tip_max
