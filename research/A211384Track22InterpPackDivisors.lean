import A211384Track22InterpPackDigits

/-!
# The complementary divisors through the square root recover the modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem psmod_spec {D : Nat} :
    psmod D n k ∣ b ↔ ∀ d, 1<d → d≤k+1 → d∣n → psget D d ∣ b ∧ psget D (n/d) ∣ b := by
  induction k with
  | zero =>
    constructor
    · intro _ d hd hh;omega
    exact fun _=>Nat.one_dvd _
  | succ k ih =>
    rw [psmod]
    split
    · rename_i he
      rw [Nat.lcm_dvd_iff, Nat.lcm_dvd_iff,ih]
      constructor
      · rintro ⟨hl,hr⟩ d hd hh hv
        by_cases ht : d=k+2
        · subst d;exact hr
        exact hl d hd (by omega) hv
      exact fun ht=>⟨fun d hd hh=>ht d hd (by omega),
        ht (k+2) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero he)⟩
    rename_i he
    rw [ih]
    constructor
    · intro ht d hd hh hv
      have hl : d≠k+2 := fun h' =>he (by rw [←h'];exact Nat.mod_eq_zero_of_dvd hv)
      exact ht d hd (by omega) hv
    exact fun ht d hd hh=>ht d hd (by omega)

theorem ps_sqrt (hn : 3≤n) : 0<Nat.sqrt n ∧ Nat.sqrt n<n := by
  have hu := Nat.lt_succ_sqrt n
  have hl := Nat.sqrt_le n
  constructor
  · by_cases hh : Nat.sqrt n=0
    · rw [hh] at hu;omega
    omega
  apply Nat.lt_of_not_ge
  intro he
  have ht := Nat.mul_le_mul (by omega : 2≤Nat.sqrt n) he
  omega

theorem psmod_eq {D : Nat} (hn : 3≤n) (ht : ∀ i, i<n → psget D i=a i) :
    psmod D n (Nat.sqrt n-1)=modulus n := by
  obtain ⟨hl,hu⟩ := ps_sqrt hn
  apply Nat.dvd_antisymm
  · apply psmod_spec.mpr
    intro d hd hh hv
    have hp := Nat.div_pos (by omega : d≤n) (by omega)
    have he := Nat.div_lt_self (by omega : 0<n) hd
    rw [ht d (by omega),ht (n/d) he]
    exact ⟨(part_spec ..).mp (Nat.dvd_refl (modulus n)) d (by omega) (by omega) hv,
      (part_spec ..).mp (Nat.dvd_refl (modulus n)) _ hp he (Nat.div_dvd_of_dvd hv)⟩
  apply (part_spec ..).mpr
  intro d hd hh hv
  by_cases h₁ : d=1
  · rw [h₁,show a 1=1 by decide];exact Nat.one_dvd _
  have hf := psmod_spec.mp (Nat.dvd_refl (psmod D n (Nat.sqrt n-1)))
  rw [←ht d hh]
  by_cases h₂ : d≤Nat.sqrt n
  · exact (hf d (by omega) (by omega) hv).1
  have h₃ := Nat.mul_div_cancel' hv
  have h₄ : 1<n/d := Nat.lt_of_mul_lt_mul_left (a:=d) (by rw [Nat.mul_one,h₃];exact hh)
  have h₅ : n/d≤Nat.sqrt n := by
    apply Nat.le_of_not_lt
    intro hc
    have := Nat.mul_le_mul (Nat.lt_of_not_ge h₂) hc
    have := Nat.lt_succ_sqrt n
    omega
  have hh' := (hf (n/d) h₄ (by omega) (Nat.div_dvd_of_dvd hv)).2
  rwa [Nat.div_div_self hv (by omega)] at hh'

end A211384Rounding
#print axioms A211384Rounding.psmod_spec
#print axioms A211384Rounding.ps_sqrt
#print axioms A211384Rounding.psmod_eq
