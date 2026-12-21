import A211384Track22FiniteReturnSilentRightCert

/-!
# Even bases divisible by three leave at most one small odd omission on the q side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_silent_right_data :
    (2∣Q 43 4 ∧ 2∣Q 43 5 ∧ 2∣Q 43 7 ∧ 2∣Q 43 9) ∧
      2∣Q 2 9 ∧ 2∣Q 2 15 ∧ 2∣Q 2 21 := by
  have h := return_silent_right_certificate.2
  rw [pscompute_get pack_certificate.1 (by decide),pscompute_get pack_certificate.1 (by decide),
    pscompute_get pack_certificate.1 (by decide),pscompute_get pack_certificate.1 (by decide),
    pscompute_get pack_certificate.1 (by decide),pscompute_get pack_certificate.1 (by decide),
    pscompute_get pack_certificate.1 (by decide)] at h
  unfold Q
  rw [show a 4=6 by decide,show a 5=7 by decide,show a 7=13 by decide,show a 9=20 by decide,
    show a 15=56 by decide,show a 21=156 by decide]
  exact ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩,h.2.2.2.2⟩

theorem return_silent_right_local (hr : Nat.Prime r) (hl : 2<r)
    (h₂ : ¬2∣Q r 2) (h₃ : ¬2∣Q r 3) (h₆ : ¬2∣Q r 6) :
    r=43 ∨ 181≤r := by
  by_cases hd : r<181
  · have h₀ := of_decide_eq_true
      (List.all_eq_true.mp return_silent_right_certificate.1 r (List.mem_range.mpr hd)) hr hl
    rw [pscompute_get pack_certificate.1 (by omega),pscompute_get pack_certificate.1 (by omega),
      pscompute_get pack_certificate.1 (by omega)] at h₀
    unfold Q at *
    rw [show a 2=3 by decide] at h₂
    rw [show a 3=4 by decide] at h₃
    rw [show a 6=12 by decide] at h₆
    exact .inl (h₀ (by omega) (by omega) (by omega))
  omega

theorem return_silent_right (hr : r∈z.primeFactors) (hh : JointSilent 2 (q*z) r)
    (ho : 2∣z) (ht : 3∣z) (hne : r≠2) :
    r=43 ∨ 181≤r := by
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
  have hl := Nat.lt_of_le_of_ne hp.two_le (Ne.symm hne)
  have hv (x : Nat) (hx : 1<x) (hs : x∣z) (hn : ¬r∣x) :
      ¬2∣Q r x := by
    have ha := (hp.coprime_iff_not_dvd.mpr hn).mul_dvd_of_dvd_of_dvd hd hs
    exact hh _ hx (Nat.dvd_trans ha (Nat.dvd_mul_left ..)) (.inl hne)
  have h₂ := hv 2 (by decide) ho (fun h=>by have := Nat.le_of_dvd (by decide) h;omega)
  have hs : r≠3 := by rintro rfl;exact h₂ (by decide)
  have h₃ : ¬r∣3 := fun h=>by have := Nat.le_of_dvd (by decide) h;omega
  have hu : 6∣z := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd ho ht
  have h₆ : ¬r∣6 := fun h=>h₃ ((hp.dvd_mul.mp (show r∣2*3 from h)).resolve_left
    (fun h=>by have := Nat.le_of_dvd (by decide) h;omega))
  exact return_silent_right_local hp hl h₂ (hv 3 (by decide) ht h₃) (hv 6 (by decide) hu h₆)

end A211384Rounding
#print axioms A211384Rounding.return_silent_right_data
#print axioms A211384Rounding.return_silent_right_local
#print axioms A211384Rounding.return_silent_right
