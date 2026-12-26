import A211384Track22RecoverScaleMass

/-!
# Lower bound for the two logarithms with opposite signs
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Polynomial Filter

noncomputable def scaleLead (n : ℕ) :=
  (Nat.lcmUpto (3*n+1):ℝ)*((scalePoly n).coeff (2*n):ℝ)

theorem scale_lead_le (hn : 1 ≤ n) :
    |scaleLead n| ≤ 2^(64*n) := by
  have hh : (Nat.lcmUpto (3*n+1):ℝ) ≤ 2^(10*(3*n+1)) := by
    exact_mod_cast tie_lcm_limit _
  have ht : |((scalePoly n).coeff (2*n):ℝ)| ≤ 8^(5*n+1) := by
    rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast scale_height n (2*n)
  rw [scaleLead,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul hh ht (abs_nonneg _) (by positivity)).trans ?_
  rw [show (8:ℝ)=2^3 by norm_num,←pow_mul,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem scale_mass_eq (n U V : ℕ) :
    ∃ r : ℤ, scaleMass n U V = scaleLead n*
      (((U:ℝ)+2*V)*Real.log 2-((U:ℝ)+V)*Real.log 3) + r := by
  obtain ⟨ha,hb,hc⟩ := scale_clear n
  obtain ⟨i,hi⟩ := scale_clear_at (by decide) ha (scale_deg n) (by omega)
  obtain ⟨j,hj⟩ := scale_clear_at (by decide) hb (scale_deg n) (by omega)
  obtain ⟨l,hl⟩ := scale_clear_at (by decide) hc (scale_deg n) (by omega)
  push_cast at hi hj hl
  rw [show Real.log 4=2*Real.log 2 by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num] at hl
  refine ⟨U*(i-j)+V*(l-j),?_⟩
  unfold scaleMass scaleI scaleLead
  rw [mul_add,mul_left_comm _ (U:ℝ),mul_left_comm _ (V:ℝ),
    mul_sub,mul_sub ((Nat.lcmUpto (3*n+1):ℝ)) _ _,hi,hj,hl]
  push_cast
  ring

theorem scale_form {U V : ℕ} (hn : Even n) (hu : 0 < U) (hv : U+V ≤ 2^k)
    (hd : (Nat.lcmUpto (3*n+1):ℝ) ≤ 3^(3*n+1)) (hk : 8*(k+3) ≤ n) :
    1/2^(80*n) ≤ |((U:ℝ)+2*V)*Real.log 2-((U:ℝ)+V)*Real.log 3| := by
  have ha := scale_mass_low hn hu V
  have ht := scale_mass_high hn hv hd hk
  obtain ⟨r,hr⟩ := scale_mass_eq n U V
  have hh : scaleMass n U V ≤ |scaleLead n*
      (((U:ℝ)+2*V)*Real.log 2-((U:ℝ)+V)*Real.log 3)| := by
    rcases le_or_gt r 0 with hr'|hr'
    · have hh : (r:ℝ) ≤ 0 := by exact_mod_cast hr'
      exact le_trans (by linarith only [hr,hh]) (le_abs_self _)
    have hh : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    exact le_trans (by linarith only [hr,ht,hh]) (neg_le_abs _)
  rw [abs_mul] at hh
  have hw := ha.trans (hh.trans (mul_le_mul_of_nonneg_right
    (scale_lead_le (by omega)) (abs_nonneg _)))
  calc
    _ ≤ (1/2^(14*n+5))/(2:ℝ)^(64*n) := by
      rw [div_div,←pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    _ ≤ _ := (div_le_iff₀' (by positivity)).mpr hw

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.scale_lead_le
#print axioms A211384Rounding.LastFall.scale_mass_eq
#print axioms A211384Rounding.LastFall.scale_form
