import A211384Track22FiniteTieTotientWeighted

/-!
# Harmonic control of the squarefree weights below a cutoff
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

open Finset

theorem tie_euler_harmonic {S : Finset ℕ} (h : ∀ p∈S, Nat.Prime p) (n : ℕ) :
    (∑ D∈S.powerset with tieItem D ≤ n, (tieItem D : ℝ)⁻¹) ≤ 1+Real.log n := by
  let T := S.powerset.filter (fun D=>tieItem D ≤ n)
  have hh : Set.InjOn tieItem (T : Set (Finset ℕ)) := by
    intro D hd E he hh
    have h1 : (tieItem D).primeFactors = D := Nat.primeFactors_prod
      (fun p hp=> h p (mem_powerset.mp (mem_filter.mp hd).1 hp))
    have h2 : (tieItem E).primeFactors = E := Nat.primeFactors_prod
      (fun p hp=> h p (mem_powerset.mp (mem_filter.mp he).1 hp))
    rwa [hh,h2,eq_comm] at h1
  have ht : T.image tieItem ⊆ Finset.Icc 1 n := by
    intro d hd
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hd
    exact mem_Icc.mpr ⟨tie_item_pos h (mem_filter.mp hD).1,(mem_filter.mp hD).2⟩
  refine le_trans ?_ (harmonic_le_one_add_log n)
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  have hv := sum_le_sum_of_subset_of_nonneg (f:=fun d:ℕ=>(d:ℝ)⁻¹) ht
    (fun i _ _ => by positivity)
  rwa [sum_image hh] at hv

theorem tie_euler_cut {S : Finset ℕ} (h : ∀ p∈S, Nat.Prime p) (hn : 1<n)
    (hl : 2*(∑ p∈S, Real.log p/(p+1:ℝ)) ≤ Real.log n) :
    tieEuler S ≤ 2*(1+Real.log n) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast Nat.lt_trans Nat.one_pos hn
  have hn'' : 0<Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hu : 0≤tieEuler S := by unfold tieEuler; positivity
  have ha := mul_le_mul_of_nonneg_left hl hu
  rw [mul_left_comm,←tie_euler_average S h] at ha
  let f (D : Finset ℕ) := (tieItem D : ℝ)⁻¹
  have hm : (∑ D∈S.powerset, (if tieItem D ≤ n then 0 else f D)*Real.log n) ≤
      ∑ D∈S.powerset, Real.log (tieItem D)*f D := by
    apply sum_le_sum
    intro D hd
    have hu : 0 ≤ f D := by unfold f; positivity
    split
    · rw [zero_mul]
      exact mul_nonneg (Real.log_nonneg (by exact_mod_cast tie_item_pos h hd)) hu
    · rename_i h'
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.log_le_log hn'
        (by exact_mod_cast Nat.le_of_not_ge h')) hu
  rw [←sum_mul] at hm
  have hv : (∑ D∈S.powerset, if tieItem D ≤ n then 0 else f D)*2 ≤ tieEuler S := by
    apply le_of_mul_le_mul_right _ hn''
    unfold f at *
    linarith
  have hw : (∑ D∈S.powerset, if tieItem D ≤ n then 0 else f D) +
      (∑ D∈S.powerset with tieItem D ≤ n, f D) = tieEuler S := by
    rw [sum_filter,←sum_add_distrib,←tie_euler_weight]
    exact sum_congr rfl (fun D _=>by unfold f;split <;> simp)
  have hy := tie_euler_harmonic h n
  unfold f at *
  linarith

end A211384Rounding
#print axioms A211384Rounding.tie_euler_harmonic
#print axioms A211384Rounding.tie_euler_cut
