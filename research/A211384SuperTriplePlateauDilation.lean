import A211384SuperTriplePlateauSpread

/-!
# Lower bound obtained by iteration of the prime square comparison
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}


theorem squares :
    ∀ᶠ d : ℕ in atTop, a d^2 < a (2*d^2) := by
  filter_upwards [small_square] with d hd
  rw [sq (a d),sq]
  exact hd d le_rfl (by omega) _ (by omega)

theorem grow_small :
    ∀ᶠ d : ℕ in atTop, ∀ j : ℕ, ∃ t : ℕ, d ≤ t ∧ 2*t ≤ (2*d)^(2^j) ∧
      a d^(2^j) ≤ a t := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp squares
  filter_upwards [eventually_ge_atTop M,eventually_gt_atTop 0] with d hd hd₀
  intro j
  induction j with
  | zero => exact ⟨d,le_rfl,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨t,ht,hw,hv⟩ := ih
    refine ⟨2*t^2,ht.trans ?_,?_,?_⟩
    · nlinarith
    · rw [pow_succ 2 j, pow_mul]
      exact (show 2*(2*t^2)=(2*t)^2 by ring).trans_le (Nat.pow_le_pow_left hw _)
    rw [pow_succ,pow_mul]
    exact (Nat.pow_le_pow_left hv 2).trans (hM t (hd.trans ht)).le

theorem all_small :
    ∀ᶠ d : ℕ in atTop, ∀ k : ℕ, 0 < k → ∀ y : ℕ, (2*d)^(2*k) ≤ y →
      a d^k < a y := by
  filter_upwards [grow_small,eventually_gt_atTop 0] with d hd hd₀
  intro k hk y hy
  let j := Nat.log 2 k + 1
  have hj : k < 2^j := Nat.lt_pow_succ_log_self (by decide) k
  have hj' : 2^j ≤ 2*k := by
    unfold j
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hk.ne')
  obtain ⟨t,ht,hw,hv⟩ := hd j
  have hh := ((hw.trans (Nat.pow_le_pow_right (by omega) hj'))).trans hy
  exact ((Nat.pow_le_pow_right (apos hd₀) hj.le).trans hv).trans_lt (increasing (by omega))

end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.all_small
