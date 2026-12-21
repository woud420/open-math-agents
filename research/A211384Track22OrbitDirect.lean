import A211384Track22OrbitBowFixed

/-!
# A single residue using the full earlier term and no predecessor alignment
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_direct {X F E K C L : Nat} (he : F < E) (hk : 0 < K)
    (hck : C ≤ K) (hx : X=K*F+C) (hs : E ∣ X*L-1) (hl : 0 < L) (hf : 0 < F) :
    E ∣ (K*L+1)-C*L ↔ residual E K ∣ E-F-1 := by
  have h₀ := Nat.mul_pos hk hf
  have h₁ := Nat.mul_pos (by omega : 0 < X) hl
  have hck₁ := Nat.mul_le_mul_right L hck
  have h₂ := Nat.le_mul_of_pos_right (K*F) hl
  have h₃ := Nat.mul_pos hk hl
  have h₄ := Nat.mul_le_mul_left K (by omega : F+1 ≤ E)
  rw [Nat.mul_succ] at h₄
  have h₅ := Nat.mul_le_mul_right L h₄
  rw [Nat.add_mul] at h₅
  rw [hx,Nat.add_mul] at hs
  have hc : Nat.Coprime L E := by
    have h₆ := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left L E) X
    have h₇ := Nat.dvd_trans (Nat.gcd_dvd_right L E) hs
    rw [hx,Nat.add_mul] at h₆
    have := Nat.dvd_sub h₆ h₇
    rw [show K*F*L+C*L-(K*F*L+C*L-1)=1 by omega] at this
    exact Nat.eq_one_of_dvd_one this
  rw [residual_spec (by omega : 0 < E),Nat.mul_comm _ K]
  have ht : E ∣ K*(E-F-1) ↔ E ∣ K*(F+1) := by
    have ha := Nat.dvd_mul_left E K
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_sub,Nat.mul_succ]
    constructor
    · intro hu
      have := Nat.dvd_sub ha hu
      rwa [show K*E-(K*E-K*F-K)=K*F+K by omega] at this
    intro hu
    rw [Nat.sub_sub]
    exact Nat.dvd_sub ha hu
  rw [ht,Nat.mul_succ]
  constructor
  · intro hd
    apply hc.symm.dvd_of_dvd_mul_right
    rw [Nat.add_mul]
    have := Nat.dvd_add hs hd
    rwa [show K*F*L+C*L-1+(K*L+1-C*L)=K*F*L+K*L by omega] at this
  intro hd
  have hv := Nat.dvd_mul_right_of_dvd hd L
  rw [Nat.add_mul] at hv
  have := Nat.dvd_sub hv hs
  rwa [show K*F*L+K*L-(K*F*L+C*L-1)=K*L+1-C*L by omega] at this

end A211384Rounding
#print axioms A211384Rounding.orbit_direct
