import A211384SuperTriplePlateauMoreFraction

/-!
# Each doubling of the exponent contributes a fixed positive reciprocal mass
-/
namespace SuperGrowth.Triple.Plateau.Shift
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
open Finset PrimeSieve A211384Strong
open scoped Topology
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}


noncomputable def H (x : ℕ) := PrimeSieve.harmonic (Pr x)

theorem Hmono : Monotone H := by
  intro x y h
  exact sum_le_sum_of_subset_of_nonneg
    (show Pr x ⊆ Pr y from filter_subset_filter _ (Ioc_subset_Ioc_right h))
    (by intros; positivity)

theorem delta :
    ∀ᶠ x : ℕ in atTop, (1:ℝ) ≤ 32*Real.log (2*x:ℕ)*(H (2*x)-H x) := by
  filter_upwards [fraction,eventually_gt_atTop 1] with x hx hx₀
  obtain ⟨h₁,_,h₂⟩ := hx _ (by omega : 6*x ≤ 5*(2*x)) le_rfl
  let T := Pr (2*x) \ Pr x
  have hs : Pr x ⊆ Pr (2*x) := filter_subset_filter _ (Ioc_subset_Ioc_right (by omega))
  have hw : (#(Pr (2*x)):ℝ) ≤ 16*#T := by
    have ht : #T + #(Pr x) = #(Pr (2*x)) := card_sdiff_add_card_eq_card hs
    exact_mod_cast (show #(Pr (2*x)) ≤ 16*#T by omega)
  have ht : (#T:ℝ) ≤ (2*x:ℕ) * (H (2*x)-H x) := by
    unfold H PrimeSieve.harmonic
    rw [← sum_sdiff_eq_sub hs, mul_sum]
    calc
      _ = ∑ _ ∈ T, (1:ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro p hp
        obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp (mem_sdiff.mp hp).1).1
        rw [← mul_div_assoc, mul_one]
        exact (le_div_iff₀ (by positivity)).mpr (by rw [one_mul]; exact_mod_cast h₂)
  have hl := Real.log_pos (by exact_mod_cast (show 1 < 2*x by omega) : (1:ℝ) < (2*x:ℕ))
  have h₃ := mul_le_mul_of_nonneg_right (hw.trans (mul_le_mul_of_nonneg_left ht
    (by norm_num : (0:ℝ) ≤ 16))) hl.le
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (2*x:ℕ))
  linarith

theorem block :
    ∀ᶠ i : ℕ in atTop, (1:ℝ) ≤ 64*(H (2^(2*i))-H (2^i)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp delta
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with i hi hi₀
  have hb (j : ℕ) (hj : j ≤ i) :
      (j:ℝ) ≤ 64*i*(H (2^(i+j))-H (2^i)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hw := ih (by omega)
      have ht := hN (2^(i+j)) (hi.trans ((show i ≤ i+j by omega).trans
        (Nat.lt_two_pow_self (n:=i+j)).le))
      rw [←pow_succ', Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at ht
      have hu : 32*((i+j+1:ℕ):ℝ)*Real.log 2 ≤ 64*i := by
        have hh : ((i+j+1:ℕ):ℝ) ≤ 2*i := by exact_mod_cast (show i+j+1 ≤ 2*i by omega)
        have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
        nlinarith
      have hm := sub_nonneg.mpr (Hmono
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i+j ≤ i+j+1)))
      have hz := mul_le_mul_of_nonneg_right hu hm
      rw [Nat.cast_succ, ←add_assoc]
      linarith
  rw [two_mul]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < i)
  linarith [hb i le_rfl]

theorem blocks (j : ℕ) :
    ∀ᶠ i : ℕ in atTop, (j:ℝ) ≤ 64*(H (2^(2^j*i))-H (2^i)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp block
  filter_upwards [eventually_ge_atTop N] with i hi
  induction j with
  | zero => simp
  | succ j ih =>
    have ht := hN (2^j*i) (hi.trans (Nat.le_mul_of_pos_left _ (by positivity)))
    rw [pow_succ', mul_assoc, Nat.cast_succ]
    linarith

end SuperGrowth.Triple.Plateau.Shift
#print axioms SuperGrowth.Triple.Plateau.Shift.blocks
