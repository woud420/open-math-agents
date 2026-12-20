import A211384Track22FiniteCofaceExact

/-!
# Adding the earlier divisors one at a time in index order
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def facePrefix (z n : Nat) := z.properDivisors.filter (· < n)
def faceBefore (p z i : Nat) := faceOld p z (facePrefix z i)
def faceAfter (p q z i : Nat) := faceNext p q z (facePrefix z i)
def faceInput (p z i : Nat) := residual (cofaceFree p z i) (faceBefore p z i)
def faceOutput (p q z i : Nat) := residual (cofaceAsk q p z i) (faceAfter p q z i)

theorem face_mem (hz : 0<z) :
    i∈facePrefix z n ↔ CornerIndex z i ∧ i<n := by
  rw [facePrefix,Finset.mem_filter,corner_row_iff hz]

theorem face_prefix_step (hz : 0<z) (hi : CornerIndex z i) :
    facePrefix z (i+1)=insert i (facePrefix z i) := by
  ext j
  rw [face_mem hz,Finset.mem_insert,face_mem hz]
  constructor
  · rintro ⟨hj,hlt⟩
    by_cases he : j=i
    · exact .inl he
    exact .inr ⟨hj,by omega⟩
  rintro (rfl|⟨hj,hlt⟩)
  · exact ⟨hi,by omega⟩
  exact ⟨hj,by omega⟩

theorem face_prefix_skip (hz : 0<z) (hi : ¬CornerIndex z i) :
    facePrefix z (i+1)=facePrefix z i := by
  ext j
  rw [face_mem hz,face_mem hz]
  exact and_congr_right fun hj=>by
    have : j≠i := fun he=>hi (he ▸ hj)
    omega

theorem face_output_pos (hp : 0<p) (hq : 0<q) (hi : 0< i) :
    0<cofaceAsk q p z i :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (q_pos hp (Nat.mul_pos hq hi)))

theorem face_prefix_mul (hp : 0<p) (hq : 0<q) (hz : 0<z) (hi : CornerIndex z i) :
    faceInput p z i*faceBefore p z i=faceBefore p z (i+1) ∧
    faceOutput p q z i*faceAfter p q z i=faceAfter p q z (i+1) := by
  simp only [faceInput,faceBefore,faceOld,faceOutput,faceAfter,faceNext,
    face_prefix_step hz hi,Finset.lcm_insert]
  exact ⟨rise_residual_lcm (coface_free_pos hp hi.1),
    rise_residual_lcm (face_output_pos hp hq hi.1)⟩

end A211384Rounding
#print axioms A211384Rounding.face_mem
#print axioms A211384Rounding.face_prefix_step
#print axioms A211384Rounding.face_prefix_skip
#print axioms A211384Rounding.face_output_pos
#print axioms A211384Rounding.face_prefix_mul
