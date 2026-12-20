import A211384Track22FiniteCofaceMerge

/-!
# Selecting an arbitrary set of columns while retaining divisibility
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def faceSelected (z n : Nat) (s : Finset Nat) := (facePrefix z n) ∩ s

theorem face_selected_step {s : Finset Nat} (hz : 0<z) (hi : CornerIndex z i) (hh : i∈s) :
    faceSelected z (i+1) s=insert i (faceSelected z i s) := by
  ext j
  simp only [faceSelected,face_prefix_step hz hi,Finset.mem_inter,Finset.mem_insert]
  by_cases hj : j=i
  · simp [hj,hh]
  simp [hj]

theorem face_selected_skip {s : Finset Nat} (hz : 0<z) (hh : ¬(CornerIndex z i ∧ i∈s)) :
    faceSelected z (i+1) s=faceSelected z i s := by
  ext j
  simp only [faceSelected,Finset.mem_inter,face_mem hz]
  by_cases hj : j=i
  · subst j
    tauto
  have hv : j< i+1 ↔ j< i := by omega
  rw [hv]

theorem face_selected_before {s : Finset Nat} (hz : 0<z) : i∉faceSelected z i s :=
  fun hi=>Nat.lt_irrefl _ ((face_mem hz).mp (Finset.mem_inter.mp hi).1).2

theorem face_before_step (hz : 0<z) (hi : CornerIndex z i) :
    faceBefore p z (i+1)=Nat.lcm (cofaceFree p z i) (faceBefore p z i) := by
  unfold faceBefore faceOld
  rw [face_prefix_step hz hi,Finset.lcm_insert]
  rfl

theorem face_row_use (hc : 0<c) :
    faceRow p q z c i j =
      faceUse (faceInput p z i) (residual c (faceBefore p z i)) (faceBefore q z j) := by
  rw [faceRow,faceRoom,residual_cancel hc,faceUse]

end A211384Rounding
#print axioms A211384Rounding.face_selected_step
#print axioms A211384Rounding.face_selected_skip
#print axioms A211384Rounding.face_selected_before
#print axioms A211384Rounding.face_before_step
#print axioms A211384Rounding.face_row_use
