import A211384Track22FiniteGreedyOriginRetainSheet

/-!
# Comparisons on all local grids charge only the repeated credits at intersections
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginInner (p z c k : Nat) :=
  ∃ i∈originCaps p z,∃ u∈originCaps p z,i≠u ∧ ∃ j∈originLocal p i k,
    j∈originLocal p u k ∧ c*faceDebit p p z j<faceCredit p p z j

theorem Peak.origin_local_max (h : Peak p p z)
    (ho : z.primeFactors.card≤s) :
    ∃ w,0<w ∧ w^(4*s)≤a (z-1) ∧ ∀ i∈originCaps p z,
      originSidePurse p i (originCurrent p (s*(4*s)))≤w := by
  have hz := Nat.zero_lt_of_lt h.base
  have hp' := Nat.zero_lt_of_lt h.pair.left.large
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos hp' hp')
  rcases (originCaps p z).eq_empty_or_nonempty with he|he
  · refine ⟨1,by decide,?_,?_⟩
    · rw [one_pow];exact positive (by have := h.base;omega)
    simp only [he,Finset.notMem_empty,IsEmpty.forall_iff,implies_true]
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image _ (fun i=>
    originSidePurse p i (originCurrent p (s*(4*s)))) he
  have hi' := ((origin_caps_iff hz).mp hi).1.1
  exact ⟨_,origin_side_purse_pos hp' hi'.1 _,h.before.origin_side_purse
    h.pair.left h.base hn hi' ho (4*s),hm⟩

theorem Peak.origin_inner_pay (h : Peak p p z) (hn : ¬Nat.Prime z)
    (ho : z.primeFactors.card≤s) (hb : 0<b) (hc : 0<c)
    (hm : ∀ j∈originSheets p z k,OriginMinor (p*p*z) (p*p*j) b)
    (he : ¬OriginInner p z c k) (hw : 0<w)
    (ht : ∀ i∈originCaps p z,originSidePurse p i k≤w) :
    OriginRatio (faceDebit p p z) (faceCredit p p z) (originSheets p z k)
      ((w*originLocalFee p z b k s*c^originLocalCount k s)^s) := by
  have hz := Nat.zero_lt_of_lt h.base
  have hp' := Nat.zero_lt_of_lt h.pair.left.large
  have hl : ∀ i∈originCaps p z, OriginRatio (faceDebit p p z) (faceCredit p p z)
      (originLocal p i k) (w*originLocalFee p z b k s) := by
    intro i hi
    have hv : ∀ j∈originLocal p i k,OriginMinor (p*p*z) (p*p*j) b :=
      fun j hj=>hm _ (Finset.mem_biUnion.mpr ⟨i,hi,hj⟩)
    exact le_trans (h.origin_local_ratio hn ho hi hb hv)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (ht i hi)))
  have hh : ∀ i∈originCaps p z,∀ u∈originCaps p z, i≠u →
      ∀ j∈originLocal p i k,j∈originLocal p u k → faceCredit p p z j≤c*faceDebit p p z j :=
    fun i hi u hu h₀ j hj h₁=>Nat.le_of_not_lt (fun h=>he ⟨i,hi,u,hu,h₀,j,hj,h₁,h⟩)
  have h₀ := origin_ratio_many
    (fun _ hi _ hj=>face_debit_pos hp' (origin_sheet_row h.pair.left hz hi hj).1.1)
    (fun _ hi _ hj=>face_credit_pos hp' hp' (origin_sheet_row h.pair.left hz hi hj).1.1)
    hl (fun _ hi=>origin_local_count hz ((origin_caps_iff hz).mp hi).1.1 ho p k) hh hc
  exact le_trans h₀ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (Nat.mul_pos (Nat.mul_pos hw (Nat.pow_pos (Nat.pow_pos hb))) (Nat.pow_pos hc))
    (origin_caps_count hz ho p)))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_inner_pay
