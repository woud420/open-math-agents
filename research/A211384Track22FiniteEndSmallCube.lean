import A211384Track22FiniteEndSmallThree
import A211384Track22InterpPackCompute

/-!
# A cubic lower bound from doubling
-/
namespace A211384Rounding

variable {n d : Nat}

set_option maxRecDepth 25000 in
set_option maxHeartbeats 50000000 in
theorem small_cube_certificate :
    0<pscompute 645 ∧ (List.range 648).all
      (fun i=>decide (324≤ i → i*i*i≤psget (pscompute 645) i))=true := by
  decide +kernel

theorem Prior.small_cube (h : Prior n) (hd : 324≤d) (hn : d<n) :
    d*d*d≤a d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases hh : d<648
    · obtain ⟨hp,hv⟩ := small_cube_certificate
      have he := List.all_eq_true.mp hv d (List.mem_range.mpr hh)
      have ht := of_decide_eq_true he
      erw [pscompute_get hp hh] at ht
      exact ht hd
    let t := d/2
    have ht : 324≤t ∧ 2*t≤d ∧ d≤2*t+1 := by unfold t;omega
    have ha := ih t (by omega) (by omega) (by omega)
    have hb := h.shift_twelve (by omega : 29≤t) (by omega)
    have hc := Nat.mul_le_mul hb ha
    rw [quot] at hc
    have hv := term_mono ht.2.1
    have hu : 4*d≤9*t := by omega
    have he := Nat.mul_le_mul (Nat.mul_le_mul hu hu) hu
    rw [Nat.mul_mul_mul_comm 4 d,Nat.mul_mul_mul_comm 9 t,
      Nat.mul_mul_mul_comm (4*4),Nat.mul_mul_mul_comm (9*9)] at he
    omega

end A211384Rounding
#print axioms A211384Rounding.small_cube_certificate
#print axioms A211384Rounding.Prior.small_cube
