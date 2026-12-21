import A211384Track22FiniteGreedyOriginAssign

/-!
# A first prime-power level outside the base is paid by the actual multiplier at its first index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def originAssignSet (p z : Nat) := (originRows p z).erase z
def originAccount (p z : Nat) := originAssign (originAssignSet p z) (cofaceFree p z)

theorem origin_active_pos (hp : 0<p) (hu : u∈originAssignSet p z) :
    0<cofaceFree p z u := coface_free_pos hp (origin_rows_pos (Finset.mem_erase.mp hu).2)

theorem origin_account_step (hp : IsPrime p) (hz : 0<z) (hu : u∈originAssignSet p z) :
    originAccount p z u∣multiplier (p*u) := by
  have hv := (Finset.mem_erase.mp hu).2
  have h₀ := ((origin_rows_iff hz).mp hv).1
  have h₁ := origin_rows_pos hv
  have hp' := Nat.zero_lt_of_lt hp.large
  have hx := Nat.mul_pos hp' h₁
  let T := originPriorLcm (originAssignSet p z) (cofaceFree p z) u
  have hh : modulus (p*u)∣T*a z := by
    apply (part_spec ..).mpr
    intro v _ hl hd
    by_cases he : v∣z
    · exact Nat.dvd_mul_left_of_dvd (divides he) _
    have h₂ : p∣v := by
      by_contra h
      exact he (Nat.dvd_trans ((hp.coprime_of_not_dvd h).symm.dvd_of_dvd_mul_left hd) h₀)
    obtain ⟨i,rfl⟩ := h₂
    have hi := Nat.lt_of_mul_lt_mul_left hl
    have hi' := Nat.dvd_trans (Nat.dvd_of_mul_dvd_mul_left hp' hd) h₀
    have hw : i∈originAssignSet p z := by
      refine Finset.mem_erase.mpr ⟨(lt_of_lt_of_le hi (Nat.le_of_dvd hz h₀)).ne,
        (origin_rows_iff hz).mpr ⟨hi',?_⟩⟩
      exact fun h=>he (by rw [Nat.mul_comm];exact (Nat.dvd_div_iff_mul_dvd hi').mp h)
    exact (residual_spec (positive (Nat.mul_pos hp' (Nat.pos_of_dvd_of_pos hi' hz)))).mp
      (Finset.dvd_lcm (f:=cofaceFree p z) (Finset.mem_filter.mpr ⟨hw,hi⟩))
  rw [originAccount,originAssign,residual_spec (origin_active_pos hp' hu),
    cofaceFree,residual_spec (positive hx),Nat.mul_assoc,←multiplier_eq hx]
  exact Nat.mul_dvd_mul_left _ hh

theorem origin_active_child (hp : IsPrime p) (hz : 0<z) (hi : i∈originCaps p z) :
    originRows p i⊆originAssignSet p z := by
  rw [originAssignSet,←origin_board_all hp hz]
  exact fun _ hu=>Finset.mem_biUnion.mpr ⟨i,hi,hu⟩

end A211384Rounding
#print axioms A211384Rounding.origin_account_step
#print axioms A211384Rounding.origin_active_child
