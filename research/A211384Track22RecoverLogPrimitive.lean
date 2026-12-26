import A211384Track22RecoverRoughCount

/-!
# An antiderivative for an integer polynomial divided by a power
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset Polynomial

noncomputable def logAtom (e : ℤ) (x : ℝ) : ℝ :=
  if e = 0 then Real.log x else x^e / (e:ℝ)

theorem logAtom_deriv {u : ℝ} (hu : 0 < u) (e : ℤ) :
    HasDerivAt (logAtom e) (u^(e-1)) u := by
  by_cases he : e = 0
  · subst e
    rw [show logAtom 0=Real.log by funext x;simp [logAtom]]
    simpa using Real.hasDerivAt_log hu.ne'
  rw [show logAtom e = fun x : ℝ => x^e / (e:ℝ) by funext x;simp [logAtom,he]]
  refine ((hasDerivAt_zpow e u (Or.inl hu.ne')).div_const (e:ℝ)).congr_deriv ?_
  have hh : (e:ℝ) ≠ 0 := by exact_mod_cast he
  field_simp

noncomputable def logPrimitive (P : ℤ[X]) (n : ℕ) : ℝ → ℝ :=
  ∑ j ∈ range (P.natDegree+1),
    fun x : ℝ => (P.coeff j : ℝ)*logAtom ((j:ℤ)-n) x

theorem logPrimitive_deriv {u : ℝ} (hu : 0 < u) (P : ℤ[X]) (n : ℕ) :
    HasDerivAt (logPrimitive P n) (P.eval₂ (Int.castRingHom ℝ) u / u^(n+1)) u := by
  have hh (j : ℕ) : HasDerivAt
      (fun x : ℝ => (P.coeff j : ℝ)*logAtom ((j:ℤ)-n) x)
      ((P.coeff j : ℝ)*u^((j:ℤ)-n-1)) u :=
    (logAtom_deriv hu _).const_mul _
  apply (HasDerivAt.sum (u:=range (P.natDegree+1)) (fun j _ => hh j)).congr_deriv
  rw [eval₂_eq_sum_range,sum_div]
  apply sum_congr rfl
  intro j _
  rw [show (j:ℤ)-n-1=j-((n+1:ℕ):ℤ) by omega,zpow_sub₀ hu.ne',
    zpow_natCast,zpow_natCast,←mul_div_assoc]
  rfl

def clears (P : ℤ[X]) (n v : ℕ) : Prop :=
  ∀ j : ℕ, (v:ℤ)^n ∣ P.coeff j * v^j

theorem logAtom_eval {P : ℤ[X]} (hc : clears P n v) (hv : 0 < v) (hj : j ≤ 128*n)
    (he : j ≠ n) :
    ∃ r : ℤ, (Nat.lcmUpto (128*n):ℝ)*((P.coeff j:ℝ)*logAtom ((j:ℤ)-n) v) = r := by
  have hj' : (j:ℤ)-n ≠ 0 := by omega
  have hu : (j:ℤ)-n ∣ (Nat.lcmUpto (128*n):ℤ) :=
    Int.dvd_natCast.mpr (tie_lcm_dvd (by omega) (by omega))
  obtain ⟨m,hm⟩ := hu
  obtain ⟨b,hb⟩ := hc j
  have h₁ : (Nat.lcmUpto (128*n):ℝ) = ((j:ℤ)-n:ℤ)* (m:ℝ) := by exact_mod_cast hm
  have h₂ : (P.coeff j:ℝ) * (v:ℝ)^j = (v:ℝ)^n*b := by exact_mod_cast hb
  have h₃ : (((j:ℤ)-n:ℤ):ℝ) ≠ 0 := by exact_mod_cast hj'
  have h₄ : (v:ℝ) ≠ 0 := by positivity
  refine ⟨m*b,?_⟩
  rw [logAtom,if_neg hj',zpow_sub₀ h₄,zpow_natCast,zpow_natCast,h₁,Int.cast_mul]
  field_simp
  linear_combination (m:ℝ)*h₂

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.logAtom_deriv
#print axioms A211384Rounding.LastFall.logPrimitive_deriv
#print axioms A211384Rounding.LastFall.logAtom_eval
