import A211384SuperTripleOffsetAll
import A211384SuperTriplePlateauLift

/-!
# Prime counts after a fixed integral dilation
-/
namespace SuperGrowth.Triple.Offset
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 4000000
variable {p q x y d m n k u v C A D t : ℕ}

open Finset PrimeSieve A211384Strong
open scoped Topology

noncomputable def mass (k n : ℕ) : ℝ := #(Pr (k*n)) * Real.log n / n

theorem dilated (hk : 0 < k) : Tendsto (mass k) atTop (𝓝 (k:ℝ)) := by
  have hs : Tendsto (fun n : ℕ => k*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hk) tendsto_id
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := (A211384Strong.pnt.comp hs).const_mul (k:ℝ)
  have ht := h.div ((tendsto_const_nhds (x:=Real.log k) |>.div_atTop hl).add_const 1)
    (by norm_num : (0:ℝ)+1 ≠ 0)
  simp only [mul_one,zero_add,div_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have h₀ : (0:ℝ) < n := by positivity
  have h₁ : (0:ℝ) < k := by positivity
  have h₂ := Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  simp only [Pi.div_apply,Function.comp_apply,scale,mass,Nat.cast_mul,Real.log_mul h₁.ne' h₀.ne']
  have h₃ : 0 < Real.log k + Real.log n :=
    add_pos_of_nonneg_of_pos (Real.log_nonneg (by exact_mod_cast hk)) h₂
  rw [div_add_one h₂.ne']
  field_simp

theorem cells (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, (2*k+2)*#(Pr (k*n)) ≤ (2*k+1)*#(Pr ((k+1)*n)) ∧
      0 < #(Pr ((k+1)*n)) := by
  have h := (dilated hk).const_mul ((2:ℝ)*k+2)
  have g := (dilated (Nat.succ_pos k)).const_mul ((2:ℝ)*k+1)
  filter_upwards [h.eventually_lt g (by push_cast; nlinarith),eventually_gt_atTop 1]
    with n he hn
  have h₀ : (0:ℝ) < n := by positivity
  have h₂ := Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  have hc : (2*k+2)*#(Pr (k*n)) < (2*k+1)*#(Pr ((k+1)*n)) := by
    unfold mass at he
    rw [←mul_div_assoc, ←mul_div_assoc, div_lt_div_iff_of_pos_right h₀,
        ←mul_assoc _ _ (Real.log _),←mul_assoc _ _ (Real.log _),
        mul_lt_mul_iff_left₀ h₂] at he
    exact_mod_cast he
  exact ⟨hc.le,Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt hc)⟩

end SuperGrowth.Triple.Offset
#print axioms SuperGrowth.Triple.Offset.dilated
#print axioms SuperGrowth.Triple.Offset.cells
