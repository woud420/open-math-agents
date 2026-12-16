import A211384SuperTriplePlateauMoreSieve

/-!
# Uniform prime count estimates on proportional intervals
-/
namespace SuperGrowth.Triple.Plateau.Shift
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
open Finset PrimeSieve A211384Strong
open scoped Topology
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}


theorem narrow :
    ∀ᶠ x : ℕ in atTop,
      (97:ℝ)*x ≤ 100*#(Pr x)*Real.log x ∧
      100*(#(Pr x):ℝ)*Real.log x ≤ 103*x ∧
      100*Real.log 2 ≤ 3*Real.log x := by
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [A211384Strong.pnt.eventually
      (lt_mem_nhds (by norm_num : (97:ℝ)/100 < 1)),
    A211384Strong.pnt.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 103/100)),
    hl.eventually (eventually_ge_atTop (100*Real.log 2)),eventually_gt_atTop 1]
    with x hx hy hh hx₀
  have ht : (0:ℝ) < x := by positivity
  have hg := Real.log_pos (by exact_mod_cast hx₀ : (1:ℝ) < x)
  unfold scale at hx hy
  have h₁ := (lt_div_iff₀ ht).mp hx
  have h₂ := (div_lt_iff₀ ht).mp hy
  exact ⟨by linarith,by linarith,by linarith⟩

theorem fraction :
    ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, 6*x ≤ 5*y → y ≤ 2*x →
      16*#(Pr x) ≤ 15*#(Pr y) ∧ 0 < #(Pr y) ∧
      (y:ℝ) ≤ 2*#(Pr y)*Real.log y := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp narrow
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 1] with x hx ht
  intro y h₁ h₂
  obtain ⟨_,hh,hl⟩ := hN x hx
  obtain ⟨hg,_,_⟩ := hN y (by omega)
  have hy₀ : 0 < y := by omega
  have hy := Real.log_pos (by exact_mod_cast (show 1 < y by omega) : (1:ℝ) < y)
  have hc : Real.log (y:ℝ) ≤ Real.log 2 + Real.log x := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by exact_mod_cast h₂)
  have hv : 100*Real.log (y:ℝ) ≤ 103*Real.log x := by linarith
  have hu := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) #(Pr x))
  have hw : (0:ℝ) < y := by positivity
  have h₃ : 6*(x:ℝ) ≤ 5*y := by exact_mod_cast h₁
  refine ⟨?_,?_,by linarith⟩
  · have : (16:ℝ)*#(Pr x) ≤ 15*#(Pr y) := by
      apply le_of_mul_le_mul_right _ hy
      linarith
    exact_mod_cast this
  by_contra! h
  rw [show #(Pr y) = 0 by omega] at hg
  norm_num at hg
  linarith

end SuperGrowth.Triple.Plateau.Shift
#print axioms SuperGrowth.Triple.Plateau.Shift.fraction
