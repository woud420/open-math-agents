import A211384Track22OrbitDirectRatio

/-!
# The strong test using the entire term after a prime forces an exact step
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_direct_next {F E K : Nat} (hf : 0 < F) (hk : 1 < K)
    (he : K*F+1 < E) :
    residual E K ∣ E-F-1 ↔ E=K*(F+1) := by
  have h₁ := Nat.le_mul_of_pos_left F (by omega : 0 < K)
  have h₂ := Nat.le_mul_of_pos_right K hf
  constructor
  · intro hd
    obtain ⟨w,hw,_,hu,_⟩ := orbit_direct_ratio (by omega : F < E) (by omega) hd
    rw [Nat.mul_succ] at hu
    have h₃ : w=1 := by
      by_cases hv : 2 ≤ w
      · have := Nat.mul_le_mul_right E hv
        omega
      omega
    rw [h₃,Nat.one_mul] at hu
    rw [Nat.mul_succ,hu]
  intro hv
  apply (residual_spec (by omega : 0 < E)).mpr
  have ht := Nat.mul_le_mul_right K (by omega : F+1 ≤ E)
  rw [Nat.succ_mul] at ht
  rw [Nat.sub_mul,Nat.one_mul,Nat.sub_mul]
  have h₄ : F*K+K=E := by rw [hv,Nat.mul_succ,Nat.mul_comm F]
  rw [Nat.sub_sub,h₄]
  exact Nat.dvd_sub (Nat.dvd_mul_right ..) (Nat.dvd_refl _)

end A211384Rounding
#print axioms A211384Rounding.orbit_direct_next
