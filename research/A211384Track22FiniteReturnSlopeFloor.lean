import A211384Track22FiniteReturnSlopeExact

/-!
# Excess rises cost whole local pitches
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- A quotient rise which exceeds the covered pitch is quantized in whole
local pitches. The odd-index increment pays all but the last. -/
theorem return_step_floor (hi : 2≤ i) (hh : Q 2 i≤Q 2 (i+1)) :
    ∃ m, Q 2 (i+1)=Q 2 i+returnStep i+m*K 2 (i+1) ∧
      (m=0 ∨ Q 2 i*(a (i+1)-a i) +
        returnStep i*a (i+1)+(m-1)*modulus (2*(i+1))≤a (2*i+1)-a (2*i)) := by
  let k := K 2 (i+1)
  have hk : 0<k := pitch_pos (by decide) (by omega)
  have hm := return_step_dvd i
  have ht : k∣Q 2 (i+1) := by
    rw [quotient_formula (by decide) (by omega : 3≤ i+1)]
    exact Nat.dvd_mul_left ..
  obtain ⟨m,hx⟩ := Nat.dvd_sub ht hm
  have hv := return_step_cost hi hh
  rw [Nat.mul_comm k] at hx
  have h₁ : Q 2 (i+1)=Q 2 i+returnStep i+m*k := by omega
  refine ⟨m,h₁,?_⟩
  have h₂ := Nat.mul_le_mul_left (Q 2 i) (term_mono (by omega : i≤ i+1))
  rw [quot] at h₂
  have h₃ := Nat.mul_le_mul_right (a (i+1)) (Nat.le_of_eq h₁.symm)
  rw [Nat.add_mul,Nat.add_mul,quot, Nat.mul_assoc m,show k=K 2 (i+1) from rfl,
    pitch (by decide) (by omega)] at h₃
  have h₄ := step_le (by omega : 3≤2*(i+1))
  rw [show 2*(i+1)-1=2*i+1 by omega] at h₄
  rcases m with _|m
  · exact .inl rfl
  right
  rw [Nat.succ_sub_one,Nat.mul_sub,quot]
  rw [Nat.succ_mul] at h₃
  omega

end A211384Rounding
#print axioms A211384Rounding.return_step_floor
