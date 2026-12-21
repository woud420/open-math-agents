import A211384Track22FiniteReturnSilentEnd

/-!
# Additional exponents of the binary part exposing the other omission
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_silent_double (hh : JointSilent 2 (q*z) 2) (hu : ¬2∣q)
    (hx : 1<x) (hd : 2*x∣z) (hn : ¬4*x∣z) :
    ¬2∣Q 2 x := by
  apply hh x hx (Nat.dvd_trans hd (Nat.dvd_mul_left ..))
  right
  rw [Nat.mul_div_assoc _ hd]
  intro ht
  have h₁ := (Nat.prime_two.dvd_mul.mp ht).resolve_left hu
  have h₂ := (Nat.dvd_div_iff_mul_dvd hd).mp h₁
  rw [Nat.mul_right_comm] at h₂
  exact hn h₂

theorem return_silent_shifted (hr : r∈z.primeFactors) (hh : JointSilent 2 (q*z) r)
    (ho : 4∣z) (ht : 3∣z) (hu : ¬2∣q)
    (hx : 1<x) (hd : 2*x∣z) (hn : ¬4*x∣z) (he : 2∣Q 2 x) :
    181≤r := by
  have hne : r≠2 := by
    rintro rfl
    exact return_silent_double hh hu hx hd hn he
  rcases return_silent_right hr hh (by omega) ht hne with hr'|hr'
  · subst r
    have h₁ := (Nat.mem_primeFactors.mp hr).2.1
    have h₂ := (by decide : Nat.Coprime 43 4).mul_dvd_of_dvd_of_dvd h₁ ho
    exact (hh _ (by decide : 1<4) (Nat.dvd_trans h₂ (Nat.dvd_mul_left ..))
        (.inl (by decide)) return_silent_right_data.1.1).elim
  exact hr'

theorem return_silent_four (hr : r∈z.primeFactors) (hh : JointSilent 2 (q*z) r)
    (ho : 4∣z) (ht : 3∣z) (hu : ¬2∣q)
    (hx : ¬8∣z ∨ 16∣z ∧ ¬32∣z ∨ 32∣z ∧ ¬64∣z ∨ 64∣z ∧ ¬128∣z ∨ 128∣z ∧ ¬256∣z) :
    181≤r := by
  rcases hx with hx|⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact return_silent_shifted hr hh ho ht hu (by decide : 1<2) ho hx (by decide)
  · exact return_silent_shifted hr hh ho ht hu (by decide : 1<8) h₁ h₂ (by decide)
  · exact return_silent_shifted hr hh ho ht hu (by decide : 1<48) (by omega) (by omega) (by decide +kernel)
  · exact return_silent_shifted hr hh ho ht hu (by decide : 1<32) h₁ h₂ (by decide +kernel)
  exact return_silent_shifted hr hh ho ht hu (by decide : 1<64) h₁ h₂ (by decide +kernel)

end A211384Rounding
#print axioms A211384Rounding.return_silent_double
#print axioms A211384Rounding.return_silent_shifted
#print axioms A211384Rounding.return_silent_four
