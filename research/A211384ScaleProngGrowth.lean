import A211384ScaleProngs

/-!
# Uniform growth at every divisor of a fall index

Whenever h is a prime divisor of n and d=n/h, the lcm of reduced
multipliers taken at d/q for q≠h prime dividing d must exceed
C·⌊h/u⌋^k·Q(u,d) for every u such that (K+1)u ≤ Kh. The cutoff
depends only on the constants C,k,K. For n=h^(i+1)q^(j+1) the lcm
consists of one multiplier and the inequality works in both orders.
-/

namespace A211384Scale
open Filter Finset OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

private theorem power_five (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ j : ℕ, (5^j)^k * a d ≤ a (5^j*d) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (SuperGrowth.fivefold (5^k))
  filter_upwards [eventually_ge_atTop N] with d hd j
  induction j with
  | zero => simp
  | succ j ih =>
    have h := hN (5^j*d) (hd.trans (Nat.le_mul_of_pos_left d (by positivity)))
    rw [pow_succ',mul_pow,mul_assoc,mul_assoc]
    exact (Nat.mul_le_mul_left _ ih).trans h.le

private theorem growth_from_base (C k K : ℕ) (hK : 0<K) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, (K+1)*d≤K*n →
      C*(n/d)^k*a d < a (2*n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (SuperGrowth.above_two (C*25^k) (2*(K+1)) K hK
    (by omega))
  filter_upwards [power_five k,eventually_ge_atTop N,eventually_gt_atTop 0] with d hg hd hd' n hn
  let j := Nat.log 5 (n/d)
  let y := 5^(j-1)
  have hy : 0<y := by unfold y;positivity
  have h₁ : (K+1)*(y*d)≤K*n := by
    by_cases h : j=0
    · simpa [y,h] using hn
    have h₂ : 5*y ≤ n/d := by
      have hp : 0<n/d := Nat.div_pos (Nat.le_of_mul_le_mul_left
        ((Nat.mul_le_mul_right d (Nat.le_succ K)).trans hn) hK) hd'
      unfold y
      rw [←pow_succ', Nat.sub_add_cancel (by omega)]
      exact Nat.pow_log_le_self 5 hp.ne'
    have h₃ := (Nat.le_div_iff_mul_le hd').mp h₂
    rw [mul_assoc] at h₃
    apply le_trans _ (Nat.mul_le_mul_left K h₃)
    rw [←mul_assoc K]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₂ : n/d ≤ 25*y := by
    apply (Nat.lt_pow_succ_log_self (by decide : 1<5) (n/d)).le.trans
    rw [show 25*y = 5^((j-1)+2) by unfold y; rw [pow_add];ring]
    exact Nat.pow_le_pow_right (by decide : 0<5) (show j.succ ≤ j-1+2 by omega)
  have h₃ := hN (y*d) (hd.trans (Nat.le_mul_of_pos_left _ hy)) (2*n) (by
    rw [mul_assoc 2,mul_left_comm K]
    exact Nat.mul_le_mul_left _ h₁)
  apply lt_of_le_of_lt _ h₃
  calc
    _ ≤ C*(25*y)^k*a d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left h₂ _))
    _ = C*25^k*(y^k*a d) := by rw [mul_pow];ring
    _ ≤ _ := Nat.mul_le_mul_left _ (hg _)

theorem above_ratio (C k K : ℕ) (hK : 0<K) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, (K+1)*d≤K*n →
      C*(n/d)^k*a d < a (2*n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (growth_from_base C k K hK)
  filter_upwards [SuperGrowth.superpolynomial (k+1),eventually_ge_atTop (C*a N)] with n hg hn d hd
  by_cases h : N≤d
  · exact hN d h n hd
  apply lt_of_le_of_lt _ (hg.trans_le (increasing.monotone (show n≤2*n by omega)))
  rw [pow_succ',mul_right_comm]
  exact Nat.mul_le_mul ((Nat.mul_le_mul_left C (increasing.monotone (by omega : d≤N))).trans hn)
    (Nat.pow_le_pow_left (Nat.div_le_self ..) _)

theorem forced (C k K : ℕ) (hK : 0<K) :
    ∀ᶠ n : ℕ in atTop, Fall n → ∀ h d u : ℕ, h.Prime → n=h*d → (K+1)*u≤K*h →
      C*(h/u)^k*mult u d < extra h d := by
  filter_upwards [above_ratio (4*C) k K hK,eventually_ge_atTop 3] with n hg hn hf h d u hh he hu
  subst n
  have hd := Nat.pos_of_mul_pos_left (show 0<h*d by omega)
  have h₁ := hg (u*d) (by rw [←mul_assoc,←mul_assoc];exact Nat.mul_le_mul_right _ hu)
  have h₂ := h₁.trans_le (low hn hf)
  change _ < 4*M (h*d) at h₂
  rw [Nat.mul_div_mul_right _ _ hd, mult_eq u,modulus_of_product hh hd] at h₂
  rw [show 4*C*(h/u)^k*(mult u d*a d) = 4*(C*(h/u)^k*mult u d*a d) by ring] at h₂
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_left h₂)

theorem forced_two (C k K : ℕ) (hK : 0<K) :
    ∀ᶠ n : ℕ in atTop, Fall n → ∀ h q i j u : ℕ, h.Prime → q.Prime → h≠q →
      n=h^(i+1)*q^(j+1) → (K+1)*u≤K*h →
      C*(h/u)^k*mult u (q*(h^i*q^j)) < missing (mult h (h^i*q^j)) (mult q (h^i*q^j)) := by
  filter_upwards [forced C k K hK] with n hg hf h q i j u hh hq hne he hu
  rw [←two_primes hh hq hne]
  exact hg hf _ _ _ hh (by rw [he,pow_succ',pow_succ' q];ring) hu

end A211384Scale
#print axioms A211384Scale.above_ratio
#print axioms A211384Scale.forced
#print axioms A211384Scale.forced_two
