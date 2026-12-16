import A211384SuperTripleGridFourth

/-!
# A positive third difference eventually forces a strict decrease of the third difference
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


theorem Convex.accumulate (h : Convex N t) (hi : t≤ i) (ht : 3^(i+k+1)<N) :
    2*(R i + k*S i) + (k:ℝ)*(k-1)*U i ≤ 2*R (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₀ := ih ((Nat.pow_le_pow_right (by decide) (by omega : i+k+1≤ i+(k+1)+1)).trans_lt ht)
    have h₁ := h.growth hi (k:=k) ht
    have h₂ : S (i+k) = R (i+(k+1))-R (i+k) := rfl
    rw [Nat.cast_succ]
    linarith only [h₀,h₁,h₂]

theorem separation (hu : 0<U i) :
    ∀ᶠ k : ℕ in atTop, 3*R i + 2*(k:ℝ)*S i <
      (2*(R i + k*S i) + (k:ℝ)*(k-1)*U i) / 4 := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((10*R i + 6*S i)/U i+1)
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop 1] with k hk hm
  have h₁ := hn.trans_le (Nat.cast_le.mpr hk)
  have h₂ : (1:ℝ)≤k := by exact_mod_cast hm
  have h₃ := (div_lt_iff₀ hu).mp (by linarith only [h₁] :
    (10*R i + 6*S i)/U i < k-1)
  have h₄ := mul_lt_mul_of_pos_left h₃ (by positivity : (0:ℝ)<k)
  have h₅ := mul_le_mul_of_nonneg_right h₂ (R_nn i)
  linarith only [h₄,h₅]

theorem overshoot (hi : t≤ i) (hu : 0<U i) :
    ∀ᶠ k : ℕ in atTop, ∀ N D : ℕ, D≤3^i → Profile N D → Convex N t → 3^(2*k+1)<N →
      7*R k < 2*R (2*k) := by
  obtain ⟨s,hs⟩ := eventually_atTop.mp (separation hu)
  obtain ⟨j,hj,hj'⟩ := slope_seed (3^i)
  filter_upwards [eventually_ge_atTop (s+i+j)] with k hk N D hd h hc ht
  let m := k-i
  have hm : i+m=k := by unfold m;omega
  have h₁ := hc.doubleSlope hu.le hi
    ((Nat.pow_le_pow_right (by decide) (by omega : i+2*m+1≤2*k+1)).trans_lt ht)
  have h₂ := hc.accumulate hi
    ((Nat.pow_le_pow_right (by decide) (by omega : i+m+1≤2*k+1)).trans_lt ht)
  have h₃ := hs m (by omega)
  have h₄ := h.compare (hd.trans hj) hj' (by omega : j≤ i+2*m) (by omega : i+2*m≤2*k) ht
  rw [hm] at h₁ h₂
  linarith only [h₁,h₂,h₃,h₄]

theorem Grid_Q_pos (j : ℕ) : 0<Q 3 (3^j) := Nat.pos_of_mul_pos_right (b:=a (3^j))
  (by rw [mul_Q];exact apos (by positivity))

theorem log_power (j m : ℕ) : L (Q 3 (3^j)^m) = m * R j := by
  rw [←L_Q]
  unfold L
  rw [Nat.cast_pow,Real.log_pow]

theorem force_fourth (hD : 0<D) (hg : 0<G) (hd : D≤3^i) (hi : t≤ i) (hu : 0<U i) :
    ∀ᶠ p : ℕ in atTop, ∀ q r : ℕ, p≤q → q≤r → p.Prime → q.Prime → r.Prime →
      a (2*(p*q*r)) ≤ G*M (p*q*r) → Profile (2*(p*q*r)) D →
      ∃ j, t≤j ∧ 3^(j+4)<2*(p*q*r) ∧ U (j+1)<U j := by
  obtain ⟨T,h⟩ := interval
  obtain ⟨s,hs⟩ := eventually_atTop.mp (overshoot hi hu)
  filter_upwards [h D G hD hg,eventually_ge_atTop (3^(s+7*(4*T+10)+T+1))] with
    p h hp₀ q r hpq hqr hp hq hr ha hf
  have hl := Nat.le_log_of_pow_le (by decide : 1<3) hp₀
  have h₁ := h q r hpq hqr hp hq hr ha hf 2 T le_rfl (by omega)
  have h₂ := L_mono (Nat.pow_pos (Grid_Q_pos _)) h₁
  rw [log_power,log_power] at h₂
  norm_num at h₂
  by_contra! h₃
  have hc : Convex (2*(p*q*r)) t := h₃
  let k := Nat.log 3 q-T
  have h₄ : 3^k≤q := (Nat.pow_le_pow_right (by decide) (Nat.sub_le (Nat.log 3 q) T)).trans
    (Nat.pow_log_le_self _ hq.pos.ne')
  have h₅ : 3^(2*k+1)<2*(p*q*r) := by
    rw [show 2*k+1=k+k+1 by omega,pow_succ,pow_add]
    have h₀ := Nat.mul_le_mul h₄ (h₄.trans hqr)
    have h₀' := Nat.mul_le_mul_right (q*r) hp.two_le
    nlinarith only [h₀,h₀',Nat.mul_pos hq.pos hr.pos]
  have h₆ : s≤k := by have := Nat.log_mono_right (b:=3) hpq;unfold k;omega
  exact (hs k h₆ _ _ hd hf hc h₅).not_ge h₂

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.overshoot
#print axioms SuperGrowth.Triple.Uniform.Grid.force_fourth
