import A211384Track22FiniteOrbitPrice
import A211384Track22JointProject

/-!
# Producing low centers by deleting divisors of an odd peak
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_project (h : Peak 2 q z) (ho : ¬2∣z) (hz : 0<z)
    (hs : 1<s) (ht : i<t) (he : s^t*x=z) : Q 2 (s^i*(q*x))≤Q 2 z := by
  have hx : 0<x := Nat.pos_of_mul_pos_left (he.symm ▸ hz)
  have h₁ : s^(t-i)*(s^i*x)=z := by
    rw [←Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel ht.le,he]
  have h₂ : 1<s^(t-i) := by
    exact lt_of_lt_of_le hs (by
      simpa using Nat.pow_le_pow_right (by omega : 0<s) (by omega : 1≤t-i))
  have h₃ : ¬2∣s^(t-i) := fun hd=>ho (dvd_trans hd ⟨_,h₁.symm⟩)
  rw [Nat.mul_left_comm (s^i) q,←h₁]
  rw [←h₁] at h
  exact h.joint_project h₂ (.inr h₃) (Nat.mul_pos (Nat.pow_pos (by omega)) hx)

theorem Peak.orbit_run (h : Peak 2 q z) (ho : ¬2∣z) (hz : 0<z)
    (hs : 2^960≤s) (he : s^(t+1)*x=z) :
    OrbitRun (2*q*z) (Q 2 z) (q*x) s t := by
  have h₀ : 2<s := by omega
  refine ⟨hs,?_,fun i _ hi=>h.orbit_project ho hz (by omega) (by omega) he⟩
  have h₁ : s*(s^t*(q*x))=q*z := by
    rw [Nat.mul_left_comm (s^t) q,Nat.mul_left_comm s q,←Nat.mul_assoc s,
      ←Nat.pow_succ',he]
  rw [Nat.mul_assoc,←h₁,←Nat.mul_assoc 2]
  have h₂ := h.pair.right.large
  have h₃ : 0<q*z := Nat.mul_pos (by omega) hz
  rw [←h₁] at h₃
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_mul_pos_left h₃)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_project
#print axioms A211384Rounding.Peak.orbit_run
