import A211384Track22OrbitDirectBoth

/-!
# A false positive determines a strictly smaller integer ratio
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_direct_ratio {F E K : Nat} (hf : F < E) (hk : 0 < K)
    (hd : residual E K ∣ E-F-1) :
    ∃ w, 0 < w ∧ w ≤ K ∧ w*E=K*(F+1) ∧
      (w=K ↔ E=F+1) ∧ (w<K → F+K ≤ (K-1)*(E-F)) := by
  have h₀ := (residual_spec (by omega : 0 < E)).mp hd
  have h₁ := Nat.mul_le_mul_left K (show F+1 ≤ E by omega)
  have h₂ := Nat.dvd_sub (Nat.dvd_mul_left E K) h₀
  rw [Nat.mul_comm (E-F-1),Nat.mul_sub,Nat.mul_one,Nat.mul_sub] at h₂
  rw [Nat.mul_succ] at h₁
  rw [show K*E-(K*E-K*F-K)=K*(F+1) by rw [Nat.mul_succ];omega] at h₂
  obtain ⟨w,hw⟩ := h₂
  rw [Nat.mul_comm E] at hw
  have h₃ := Nat.mul_pos hk (by omega : 0 < F+1)
  have h₄ := Nat.mul_le_mul_left K (show F+1 ≤ E by omega)
  rw [hw] at h₃ h₄
  refine ⟨w,Nat.pos_of_mul_pos_right h₃,Nat.le_of_mul_le_mul_right h₄ (by omega),hw.symm,?_,?_⟩
  · constructor
    · intro hh
      rw [hh] at hw
      exact (Nat.eq_of_mul_eq_mul_left hk hw).symm
    intro hh
    rw [←hh] at hw
    exact (Nat.eq_of_mul_eq_mul_right (by omega : 0 < E) hw).symm
  intro hv
  have hh := Nat.mul_le_mul_right E hv
  rw [Nat.succ_mul,←hw,Nat.mul_succ] at hh
  have := Nat.mul_le_mul_left K (Nat.le_of_lt hf)
  rw [Nat.sub_mul,Nat.one_mul,Nat.mul_sub]
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_direct_ratio
