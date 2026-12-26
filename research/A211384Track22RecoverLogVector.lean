import A211384Track22RecoverLogBox

/-!
# The logarithmic distance between distinct members of an exponent box
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset
variable {E F G Y X : ℕ} {v w : ℕ → ℕ}

theorem logNumber_eq (hb : 0 < b) (v : ℕ → ℕ) (E : ℕ) :
    Real.log (logNumber b E v) = ∑ i ∈ range 32,
      ((v i:ℝ) * Real.log (b+i+1:ℕ) + ((E-v i:ℕ):ℝ) * Real.log (b+i:ℕ)) := by
  rw [logNumber,Nat.cast_prod,Real.log_prod (by intros;positivity)]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow]

theorem logNumber_dist (hb : 0 < b) (hv : supportedExp (range 32) E v)
    (hw : supportedExp (range 32) E w) :
    Real.log (logNumber b E v) - Real.log (logNumber b E w) =
      logLinear b (fun i => (v i:ℤ) - w i) := by
  rw [logNumber_eq hb,logNumber_eq hb,←sum_sub_distrib,logLinear]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.cast_sub (hv.1 i hi),Nat.cast_sub (hw.1 i hi),Int.cast_sub,Int.cast_natCast,
    Int.cast_natCast]
  ring

theorem logNumber_sep (hn : 0 < n) (he : Even n)
    (hb : 2^4096 ≤ b) (hb' : b+33 ≤ 2^4097) (hx : E ≤ 2^n)
    (hv : supportedExp (range 32) E v) (hw : supportedExp (range 32) E w) (hne : v ≠ w) :
    1/2^(540000*n) ≤
      |Real.log (logNumber b E v) - Real.log (logNumber b E w)| := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hi' : i ∈ range 32 := by
    by_contra hh
    exact hi ((hv.2 i hh).trans (hw.2 i hh).symm)
  rw [logNumber_dist (lt_of_lt_of_le (Nat.pow_pos (by decide)) hb) hv hw]
  refine logSeparation hn he hb hb' ?_ (mem_range.mp hi') ?_
  · intro j hj
    have h₁ : (v j:ℝ) ≤ 2^n := by exact_mod_cast (hv.1 j (mem_range.mpr hj)).trans hx
    have h₂ : (w j:ℝ) ≤ 2^n := by exact_mod_cast (hw.1 j (mem_range.mpr hj)).trans hx
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,abs_sub_le_iff]
    exact ⟨le_trans (sub_le_self _ (Nat.cast_nonneg _)) h₁,
      le_trans (sub_le_self _ (Nat.cast_nonneg _)) h₂⟩
  exact sub_ne_zero.mpr (by exact_mod_cast hi)

theorem log_upper_of_close (hx : 0 < X) (hy : 0 < Y) (hf : 0 < F)
    (hc : F*X ≤ F*Y+Y) : Real.log ((X:ℝ)/Y) ≤ 1/F := by
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  have ht : (F:ℝ)*X ≤ (F:ℝ)*Y+Y := by exact_mod_cast hc
  field_simp
  linarith

theorem log_anchor_ordered (hx : 0 < X) (hy : 0 < Y) (hf : 2 ≤ F) (hg : 0 < G)
    (hc : F*X ≤ F*Y+Y) (hl : Y ≤ X)
    (hh : 1/(G:ℝ) ≤ |Real.log (X:ℝ)-Real.log (Y:ℝ)|) :
    G*Y+Y ≤ G*X ∧ F*X ≤ F*Y+2*Y := by
  have h₁ : (Y:ℝ) ≤ X := by exact_mod_cast hl
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [abs_of_nonneg (sub_nonneg.mpr h₂),←Real.log_div (by positivity) (by positivity)] at hh
  exact step_log_bounds hx hy hg hf hh (log_upper_of_close hx hy (by omega) hc)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.logNumber_eq
#print axioms A211384Rounding.LastFall.logNumber_dist
#print axioms A211384Rounding.LastFall.logNumber_sep
#print axioms A211384Rounding.LastFall.log_upper_of_close
#print axioms A211384Rounding.LastFall.log_anchor_ordered
