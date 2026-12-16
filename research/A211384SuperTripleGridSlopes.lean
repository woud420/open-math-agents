import A211384SuperTripleGridRestrict

/-!
# Growth of the consecutive tripling ratios on a smooth power grid
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}


namespace Uniform.Grid

open Narrow
variable {u v m n k D : ℕ}


variable {w X Y Z i j : ℕ}

noncomputable def F (i : ℕ) := f (3^i)
noncomputable def R (i : ℕ) := F (i+1) - F i

theorem pf (i : ℕ) : factors (3^i) := ⟨i,0,by simp⟩

theorem F_mono (h : i≤j) : F i ≤ F j := f_mono (by positivity)
  (Nat.pow_le_pow_right (by decide) h)

theorem R_nn (i : ℕ) : 0 ≤ R i := sub_nonneg.mpr (F_mono (by omega))

theorem R_far (A : ℝ) : ∀ᶠ i : ℕ in atTop, A < R i := by
  obtain ⟨C,hC⟩ := exists_nat_gt (Real.exp A)
  have hc : (0:ℝ)<C := (Real.exp_pos A).trans hC
  have hc' : 0<C := by exact_mod_cast hc
  obtain ⟨n,hn⟩ := eventually_atTop.mp (above_two C 3 1 (by decide) (by decide))
  filter_upwards [eventually_ge_atTop n] with i hi
  have hi' : n≤3^i := hi.trans (Nat.lt_pow_self (by decide : 1<3)).le
  have h := hn (3^i) hi' (3^(i+1)) (by rw [pow_succ'];omega)
  have h' : L (C*a (3^i)) ≤ L (a (3^(i+1))) :=
    L_mono (Nat.mul_pos hc' (apos (by positivity))) h.le
  rw [L_mul hc' (apos (by positivity))] at h'
  have h₀ : A < L C := by
    simpa [L] using Real.log_lt_log (Real.exp_pos A) hC
  exact lt_sub_iff_add_lt.mpr ((add_lt_add_left h₀ _).trans_le h')

theorem slope_seed (D : ℕ) : ∃ i, D≤3^i ∧ R i ≤ R (i+1) := by
  obtain ⟨j,hj,hj'⟩ := ((R_far (R D)).and (eventually_ge_atTop D)).exists
  by_contra! hf
  have h : ∀ i, D≤ i → R i ≤ R D := by
    intro i hi
    induction i,hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      exact (hf i (hi.trans (Nat.lt_pow_self (by decide : 1<3)).le)).le.trans ih
  exact hj.not_ge (h j hj')

theorem Profile.increase (h : Profile N D) (hd : D≤3^t) (hs : R t ≤ R (t+1))
    (hi : t≤ i) (ht : 3^(i+2)<N) : R i ≤ R (i+1) := by
  induction i,hi using Nat.le_induction with
  | base => exact hs
  | succ i hi ih =>
    have h₀ := ih ((Nat.pow_le_pow_right (by decide) (by omega : i+2≤ i+1+2)).trans_lt ht)
    have h₁ := (h 3 3 3 (3^i) (.inl rfl) (.inl rfl) (.inl rfl) (pf i)
      (hd.trans (Nat.pow_le_pow_right (by decide) hi)) (by
        rw [show 3*3*3*3^i=3^(i+1+2) by rw [pow_add,pow_succ];ring]
        exact ht)).log (by decide) (by decide) (by decide) (by positivity) (by decide)
    rw [show L 1=0 by simp [L],zero_add] at h₁
    unfold R F at h₀ ⊢
    simp only [pow_succ'] at h₀ ⊢
    simp only [mul_assoc] at h₁
    linarith only [h₀,h₁]

theorem Profile.compare (h : Profile N D) (hd : D≤3^t) (hs : R t ≤ R (t+1))
    (hi : t≤ i) (hj : i≤j) (ht : 3^(j+1)<N) : R i ≤ R j := by
  induction j,hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    exact (ih ((Nat.pow_le_pow_right (by decide) (by omega : j+1≤j+1+1)).trans_lt ht)).trans
      (h.increase hd hs (hi.trans hj) ht)

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.R_far
#print axioms SuperGrowth.Triple.Uniform.Grid.slope_seed
#print axioms SuperGrowth.Triple.Uniform.Grid.Profile.compare
