import A211384Track22FiniteGreedyOriginPanelRate

/-!
# Different selected deletions supply incomparable earlier multiplier indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem origin_panel_swap (hp : IsPrime p) (hq : IsPrime q) (hi : i∣z) (hj : j∣z)
    (hu : u∣q*i) (hh : ¬u∣q*j) (hz : 0<z) (he : ¬p∣z/j) : ¬u∣p*j := by
  intro hd
  have h₀ : u∣q*z := Nat.dvd_trans hu (Nat.mul_dvd_mul_left _ hi)
  have hu' := Nat.pos_of_dvd_of_pos h₀ (Nat.mul_pos (Nat.zero_lt_of_lt hq.large) hz)
  rcases hp.factors _ ((residual_spec hu').mpr hd) with h|h
  · exact hh ((residual_spec hu').mp (by rw [h];exact one_dvd _))
  by_cases h' : p=q
  · exact hh (by rwa [←h'])
  have hv : p∣q*(z/j) := by
    rw [←h,residual_spec hu',Nat.mul_assoc,Nat.div_mul_cancel hj]
    exact h₀
  exact he (((Nat.coprime_primes (prime_iff.mp hp) (prime_iff.mp hq)).mpr h').dvd_of_dvd_mul_left hv)

theorem origin_panel_active (hp : 0<p) (hi : CornerIndex z i)
    (hu : u∣i) (he : 1<cofaceFree p z u) : ¬p∣z/i ∧ ¬p*u∣z := by
  have hv := Nat.pos_of_dvd_of_pos hu hi.1
  have hh : ¬p*u∣z := by
    intro hd
    have hh : cofaceFree p z u ∣ 1 := (residual_spec (positive (Nat.mul_pos hp hv))).mpr
      (by rw [Nat.one_mul];exact divides hd)
    exact Nat.not_le_of_gt he (Nat.le_of_dvd (by decide) hh)
  exact ⟨fun hd=>hh (Nat.dvd_trans (Nat.mul_dvd_mul hd hu) (dvd_of_eq hi.complement.2.2)),hh⟩

theorem origin_panel_cross (hp : IsPrime p) (hq : IsPrime q) (hs : p≠q)
    (hu : u∣z) (hj : j∣z) (hz : 0<z) (hh : ¬p*u∣z) : ¬p*u∣q*j := by
  intro hd
  have h₀ := Nat.dvd_trans hd (Nat.mul_dvd_mul_left _ hj)
  have hu' := Nat.pos_of_dvd_of_pos hu hz
  obtain ⟨k,hk⟩ := hu
  rw [hk,Nat.mul_comm p,Nat.mul_left_comm] at h₀
  have hv := ((Nat.coprime_primes (prime_iff.mp hp) (prime_iff.mp hq)).mpr hs).dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left hu' h₀)
  exact hh (by rw [hk,Nat.mul_comm p];exact Nat.mul_dvd_mul_left _ hv)

end A211384Rounding
#print axioms A211384Rounding.origin_panel_swap
#print axioms A211384Rounding.origin_panel_active
#print axioms A211384Rounding.origin_panel_cross
