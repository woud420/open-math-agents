import A211384Track22OffsetLEnergy

open Nat Finset Real
open scoped BigOperators
namespace OffsetSieve
noncomputable section

variable {M p B R Y : ℕ} {S P : SetP}

theorem F_zero (hR : 0<R) (hS : R < number S) : F R S = 0 := by
  have hn := Real.log_le_log (by exact_mod_cast hR : 0 < (R:ℝ))
    (show (R:ℝ) ≤ number S by exact_mod_cast hS.le)
  exact max_eq_left (sub_nonpos.mpr hn)

theorem F_bound (h : Good M S) (hR : 0<R) (hY : R≤Y) :
    0 ≤ F R S ∧ F R S ≤ Real.log Y := by
  have hv := Real.log_nonneg (by exact_mod_cast h.pos : 1 ≤ (number S:ℝ))
  have hh := Real.log_nonneg (by exact_mod_cast hR : 1 ≤ (R:ℝ))
  have hn := Real.log_le_log (by exact_mod_cast hR : 0 < (R:ℝ))
    (show (R:ℝ) ≤ Y by exact_mod_cast hY)
  exact ⟨le_max_left _ _,max_le (by linarith) (by linarith)⟩

theorem Good.norm_F (h : Good M P) (hR : 0<R) (hr : R≤Y) (hy : 2 ≤ Real.log Y) :
    norm P (F R) ≤ (R : ℝ) * (9 * (Real.log Y)^3) := by
  apply h.norm_bound hy hr _ (fun _ _ => F_zero hR)
  intro S hs
  have hh := F_bound (h.sub hs) hR hr
  rw [abs_of_nonneg hh.1]
  exact hh.2

theorem Good.norm_dif (h : Good M P) (hR : 0<R) (hr : R≤Y) (hy : 2 ≤ Real.log Y)
    (hp : p∈P) : norm (P.erase p) (dif (F R) p) ≤ (R : ℝ) * (9 * (Real.log Y)^3) := by
  apply (h.sub (erase_subset p P)).norm_bound hy hr
  · intro S hS hh
    have hs : p ∉ S := fun hv => notMem_erase p P (hS hv)
    have he : number (insert p S) = p * number S := by simp [number,hs]
    have hu := Nat.le_mul_of_pos_left (number S) (h p hp).1.pos
    rw [dif,F_zero hR hh,F_zero hR (by rw [he];exact hh.trans_le hu),sub_zero]
  intro S hS
  have hh := hS.trans (erase_subset p P)
  obtain ⟨h₁,h₂⟩ := F_bound (h.sub hh) hR hr
  obtain ⟨h₃,h₄⟩ := F_bound (h.sub (insert_subset hp hh)) hR hr
  rw [dif,abs_le]
  constructor <;> linarith

theorem Good.norm_nonneg (h : Good M P) (G : SetP → ℝ) : 0 ≤ norm P G :=
  Finset.sum_nonneg fun _ hs => mul_nonneg (abs_nonneg _) (h.sub (mem_powerset.mp hs)).err_pos.le

theorem Good.one_le_norm (h : Good M P) (G : SetP → ℝ) :
    |lin P G 1| ≤ norm P G := by
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro S hS
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [D,Finset.abs_prod]
  apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
  intro p hp
  have hr := (h p ((mem_powerset.mp hS) hp)).1
  have hv : 0<(p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hr.one_lt)
  simp only [J,hp,↓reduceIte,bit,show ¬ p∣1 by simpa using hr.ne_one,
    mul_zero,sub_zero,abs_of_nonneg (by positivity : 0≤1/((p:ℝ)-1))]
  exact div_le_div_of_nonneg_right (by linarith) hv.le


end
end OffsetSieve
