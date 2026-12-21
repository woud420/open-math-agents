import A211384Track22FiniteReturnSilentRight

/-!
# Exposing both omissions with a small odd divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- An exact single factor two in z exposes odd multipliers, whereas a
larger power of two exposes the corresponding shifted multipliers. -/
theorem return_silent_two (ho : 2∣z) (hn : ¬4∣z) (hu : ¬2∣q)
    (hh : JointSilent 2 (q*z) 2) (hx : 1<x) (hd : x∣z) (he : ¬2∣x) :
    ¬2∣Q 2 x := by
  have h₁ := (Nat.prime_two.coprime_iff_not_dvd.mpr he).mul_dvd_of_dvd_of_dvd ho hd
  have h₂ := Nat.dvd_trans h₁ (Nat.dvd_mul_left z q)
  apply hh x hx h₂
  right
  obtain ⟨j,hj⟩ := h₁
  rw [hj,Nat.mul_left_comm q,
      Nat.mul_div_cancel_left _ (by omega : 0<2*x)]
  intro hi
  have h₃ := (Nat.prime_two.dvd_mul.mp hi).resolve_left hu
  obtain ⟨w,hw⟩ := h₃
  apply hn
  exact ⟨x*w,by rw [hj,hw];ring⟩

theorem return_silent_right_many (hr : r∈z.primeFactors)
    (hh : JointSilent 2 (q*z) r) (ho : 2∣z) (ht : 3∣z)
    (hn : ¬4∣z) (hu : ¬2∣q) (he : 9∣z ∨ 15∣z ∨ 21∣z) :
    181≤r := by
  have hd := return_silent_right_data
  have hne : r≠2 := by
    rintro rfl
    rcases he with h|h|h
    · exact return_silent_two ho hn hu hh (by decide) h (by decide) hd.2.1
    · exact return_silent_two ho hn hu hh (by decide) h (by decide) hd.2.2.1
    exact return_silent_two ho hn hu hh (by decide) h (by decide) hd.2.2.2
  rcases return_silent_right hr hh ho ht hne with hr'|hr'
  · subst r
    have h₁ := (Nat.mem_primeFactors.mp hr).2.1
    have h₂ (k : Nat) (hk : 1<k) (hv : k∣z) (hc : Nat.Coprime 43 k) (hg : 2∣Q 43 k) : False :=
      hh _ hk (Nat.dvd_trans (hc.mul_dvd_of_dvd_of_dvd h₁ hv) (Nat.dvd_mul_left ..))
        (.inl (by decide)) hg
    rcases he with h|h|h
    · exact (h₂ 9 (by decide) h (by decide) hd.1.2.2.2).elim
    · exact (h₂ 5 (by decide) (Nat.dvd_trans (by decide : 5∣15) h)
        (by decide) hd.1.2.1).elim
    exact (h₂ 7 (by decide) (Nat.dvd_trans (by decide : 7∣21) h)
      (by decide) hd.1.2.2.1).elim
  exact hr'

end A211384Rounding
#print axioms A211384Rounding.return_silent_two
#print axioms A211384Rounding.return_silent_right_many
