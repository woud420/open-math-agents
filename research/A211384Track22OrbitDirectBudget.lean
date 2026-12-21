import A211384Track22OrbitDirectFull

/-!
# A bound on the cancelled part in terms of the greedy multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_direct_budget {F E K M : Nat} (he : F < E)
    (hd : residual E K ∣ E-F-1) (hm : E ≤ F+M)
    (hb : Nat.gcd E K*M ≤ E) :
    E=F+1 := by
  by_cases ht : 0 < E-F-1
  · have hh := Nat.le_of_dvd ht hd
    have hg := Nat.gcd_pos_of_pos_left K (by omega : 0 < E)
    have hu := Nat.mul_lt_mul_of_pos_right (by omega : residual E K < M) hg
    rw [residual_mul,Nat.mul_comm M] at hu
    omega
  omega

theorem orbit_direct_fail {F E K M : Nat} (he : F < E)
    (hd : residual E K ∣ E-F-1) (hm : E ≤ F+M) (hn : E ≠ F+1) :
    E ≤ Nat.gcd E K*(M-1) ∧ Nat.gcd E F ∣ K := by
  have ht := Nat.le_of_dvd (by omega : 0 < E-F-1) hd
  have h₁ := Nat.mul_le_mul_right (Nat.gcd E K) (by omega : residual E K ≤ M-1)
  rw [residual_mul,Nat.mul_comm (M-1)] at h₁
  have h₂ := (residual_spec (by omega : 0 < E)).mp hd
  have h₃ := Nat.dvd_trans (Nat.gcd_dvd_left E F) h₂
  have h₄ := Nat.dvd_mul_right_of_dvd (Nat.dvd_sub (Nat.gcd_dvd_left E F)
    (Nat.gcd_dvd_right E F)) K
  have h₅ := Nat.dvd_sub h₄ h₃
  rw [Nat.sub_mul (E-F),Nat.one_mul] at h₅
  have := Nat.le_mul_of_pos_left K (by omega : 0 < E-F)
  rw [show (E-F)*K-((E-F)*K-K)=K by omega] at h₅
  exact ⟨h₁,h₅⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_direct_budget
#print axioms A211384Rounding.orbit_direct_fail
