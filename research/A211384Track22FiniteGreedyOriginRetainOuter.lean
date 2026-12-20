import A211384Track22FiniteGreedyOriginRetainCaps

/-!
# The product outside the union of local grids costs a single tail
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originSheets (p z k : Nat) := (originCaps p z).biUnion (fun i=>originLocal p i k)

theorem origin_sheet_row (hp : IsPrime p) (hz : 0<z) (hi : i∈originCaps p z)
    (hj : j∈originLocal p i k) : CornerIndex z j ∧ ¬p∣z/j := by
  obtain ⟨⟨hi,_⟩,he⟩ := (origin_caps_iff hz).mp hi
  have hv := origin_local_sub hp.large hi.1 _ hj
  have hx := ((origin_rows_iff hi.1).mp hv).1
  have hu := (origin_rows_iff hz).mp (origin_rows_child hz hi.2.2 he hp hv)
  exact ⟨⟨origin_rows_pos hv,lt_of_le_of_lt (Nat.le_of_dvd hi.1 hx) hi.2.1,hu.1⟩,hu.2⟩

theorem origin_sheet_prefix (hp : IsPrime p) (hz : 0<z) (k : Nat) :
    originSheets p z k⊆facePrefix z z := by
  intro j hj
  obtain ⟨i,hi,hj⟩ := Finset.mem_biUnion.mp hj
  have hv := (origin_sheet_row hp hz hi hj).1
  exact (face_mem hz).mpr ⟨hv,hv.2.1⟩

theorem origin_outside_sheets (hp : 0<p) (hz : 0<z) (hk : k≤m) :
    (∏ i∈facePrefix z z \ originSheets p z m,faceDebit p p z i)∣originPurse p z 1 k := by
  have hv := positive hz
  have hm : 0<originPurse p z 1 k := origin_purse_pos hp hz _ _
  let s := facePrefix z z \ originSheets p z m
  have hh : ∀ i∈s,a (p*i)∣originPurse p z 1 k*a z := by
    intro i hi
    obtain ⟨hi',he⟩ := Finset.mem_sdiff.mp hi
    have hi := ((face_mem hz).mp hi').1
    by_cases hu : p∣z/i
    · rw [Nat.dvd_div_iff_mul_dvd hi.2.2,Nat.mul_comm i] at hu
      exact Nat.dvd_mul_left_of_dvd (divides hu) _
    obtain ⟨j,hj,hd⟩ := origin_cap_above hz hi hu
    have hw : i∉originLayer z k := fun h=>he (Finset.mem_biUnion.mpr
      ⟨j,hj,origin_layer_target hz h ((origin_caps_iff hz).mp hj).1.1 hd hk⟩)
    simpa only [Nat.mul_one] using origin_purse_covers hp hz hi hw 1
  have ht := (origin_face_prefix hp hz (Nat.mul_pos hm hv) (Nat.dvd_mul_left ..) hh z p).2
  rw [Finset.inter_eq_right.mpr (show s⊆facePrefix z z from Finset.sdiff_subset)] at ht
  exact Nat.dvd_of_mul_dvd_mul_right hv ht

theorem origin_outer_ratio (hp : IsPrime p) (hz : 0<z) (hk : k≤m)
    (hr : OriginRatio (faceDebit p p z) (faceCredit p p z) (originSheets p z m) b) :
    faceDebits p p z z≤originPurse p z 1 k*b*faceCredits p p z z := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hv : 0<faceCredits p p z z := face_credits_pos hp' hp' hz
  have ht := Nat.le_of_dvd hv (Finset.prod_dvd_prod_of_subset _ _ _ (origin_sheet_prefix hp hz m))
  have hu := Nat.le_of_dvd (origin_purse_pos hp' hz _ _) (origin_outside_sheets hp' hz hk)
  rw [faceDebits,←Finset.prod_sdiff (origin_sheet_prefix hp hz m),Nat.mul_assoc]
  exact Nat.mul_le_mul hu (le_trans hr (Nat.mul_le_mul_left _ ht))

end A211384Rounding
#print axioms A211384Rounding.origin_outer_ratio
