import A211384Track22FiniteGreedyOriginWidePayCubeResult

/-!
# The prime directions detected by one multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K S T : Finset Nat}

def originPattern (K : Finset Nat) (x d : Nat) :=
  K.filter fun r=>¬d∣originFaceIndex x (K.erase r)

open scoped Classical in
noncomputable def originPatternSets (K : Finset Nat) (n x z u : Nat) :=
  (originPayCube K).filter fun S=>∃ d,z≤d ∧ d<n ∧ d∣n ∧ ¬d∣x ∧ u∣multiplier d ∧ originPattern K x d=S

theorem origin_pattern_mono (K : Finset Nat) (x : Nat) (hd : d∣y) :
    originPattern K x d⊆originPattern K x y := by
  intro r hr
  obtain ⟨hr,he⟩ := Finset.mem_filter.mp hr
  exact Finset.mem_filter.mpr ⟨hr,fun h=>he (Nat.dvd_trans hd h)⟩

theorem origin_pattern_subset (hs : S⊆K) (hd : d∣originFaceIndex x S) :
    originPattern K x d⊆S := by
  intro r hr
  obtain ⟨hr,he⟩ := Finset.mem_filter.mp hr
  by_contra! hn
  apply he
  apply Nat.dvd_trans hd
  apply origin_face_index_mono
  intro s h
  exact Finset.mem_erase.mpr ⟨by rintro rfl;contradiction,hs h⟩

theorem OriginFace.pattern_piece (o : OriginFace n x c K) (hn : 0<n)
    (hs : S⊂K) (hd : d∣originFaceIndex x S) (ht : z≤d) (hb : u∣multiplier d)
    (hr : r∈S) (he : ¬d∣originFaceIndex x (S.erase r)) :
    originPattern K x d∈originPatternSets K n x z u ∧ r∈originPattern K x d := by
  classical
  have h₁ : r∈originPattern K x d := Finset.mem_filter.mpr ⟨hs.1 hr,fun h=>
    Finset.notMem_erase _ _ (o.separate hs.1 (Finset.erase_subset r K) hr hd he h)⟩
  have h₂ := origin_pattern_subset hs.1 hd
  have h₃ := lt_of_le_of_lt (Nat.le_of_dvd (o.pos hs.1) hd) (o.strict hn hs)
  have h₄ : originPattern K x d⊂K := ⟨h₂.trans hs.1,fun h=>hs.2 (h.trans h₂)⟩
  have h₅ : ¬d∣x := fun h=>he (Nat.dvd_trans h (Nat.dvd_mul_left ..))
  exact ⟨Finset.mem_filter.mpr ⟨origin_pay_cube_iff.mpr
    ⟨h₄,Finset.card_pos.mpr ⟨r,h₁⟩⟩,d,ht,h₃,Nat.dvd_trans hd (o.dvd hs.1),h₅,hb,rfl⟩,h₁⟩

end A211384Rounding
#print axioms A211384Rounding.origin_pattern_mono
#print axioms A211384Rounding.origin_pattern_subset
#print axioms A211384Rounding.OriginFace.pattern_piece
