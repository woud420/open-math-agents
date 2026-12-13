import A211384BridgeExceptions

/-!
# Vanishing discrepancies force superpolynomially large missing factors

If H is polynomial in p, every zero requires a large prime q. Iterating
the fivefold growth estimate shows that both B/a((p²−1)/q) and
C/a(p(p−1)/q) grow faster than every power of p. Their ratio equals
H/L. In particular the common divisor of the two quotients grows faster
than any power as well.
-/

namespace A211384Bridge
open Filter Finset A211384LowMass A211384Research
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2000

private theorem iterate_power (r : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ j : ℕ, (5^j)^r * a p ≤ a (5^j*p) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (SuperGrowth.fivefold (5^r))
  filter_upwards [eventually_ge_atTop N] with p hp
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have h := hN (5^j*p) (hp.trans (Nat.le_mul_of_pos_left p (by positivity)))
    rw [pow_succ', mul_pow, mul_assoc, mul_assoc]
    exact (Nat.mul_le_mul_left _ ih).trans h.le

theorem quotient_large (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q d : ℕ, p < q^401 → p ≤ d →
      p^D * a d < a (q*d) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (iterate_power (802*D+1))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (25^401),eventually_ge_atTop 1]
    with p hp hl hp1 q d hq hd
  let j := Nat.log 5 q
  let z := 5^j
  have hq' : 25 < q := (Nat.pow_lt_pow_iff_left (by decide : 401 ≠ 0)).mp (hl.trans_lt hq)
  have h₀ : q < 5*z := by
    unfold z j
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) _
  have hz : 5 ≤ z := by omega
  have h₁ : q ≤ z^2 := by rw [sq]; exact h₀.le.trans (Nat.mul_le_mul_right _ hz)
  have h₂ : p ≤ z^802 := by
    rw [show 802=2*401 by decide,pow_mul]
    exact hq.le.trans (Nat.pow_le_pow_left h₁ _)
  have h₃ : p^D < z^(802*D+1) := by
    apply (Nat.pow_le_pow_left h₂ D).trans_lt
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by omega : 1 < z) (Nat.lt_succ_self _)
  have h₄ : z ≤ q := Nat.pow_log_le_self 5 (by omega : q ≠ 0)
  exact (Nat.mul_lt_mul_of_pos_right h₃ (positive d (by omega))).trans_le
    ((hN d (hp.trans hd) j).trans (A211384ABC.increasing.monotone (Nat.mul_le_mul_right d h₄)))

theorem exceptional_ratio {p H L q R S : ℕ} (hp : p.Prime)
    (hH : 0 < H) (hq : q ∈ exceptional p H)
    (hR : a (p^2-1) = R * a ((p^2-1)/q))
    (hS : a (p*(p-1)) = S * a (anchor p q*p))
    (hb : a (p^2-1) = a (p-1)*(a p*H+1))
    (hc : a (p*(p-1)) = a (p-1)*(a p*L)) :
    R*L = S*H := by
  obtain ⟨hq',he⟩ := mem_filter.mp hq
  obtain ⟨h₀,h₁,h₂⟩ := zero_shape hp.pos hH (quot_pos hq') hR hb he
  have ht := Nat.sub_pos_of_lt (A211384ABC.increasing h₀)
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (positive p hp.pos) ht)
  rw [← h₂] at hc
  rw [coeff_eq hp.pos,h₁] at hS
  symm
  linear_combination hc - hS

theorem exceptional_quotients (D K : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ H L : ℕ, 0 < H → H ≤ p^(2*D) →
      a (p^2) = a p*(a (p-1)*H+1) → a (p^2-1) = a (p-1)*(a p*H+1) →
      a (p*(p-1)) = a (p-1)*(a p*L) →
      ∀ q ∈ exceptional p H, ∃ R S : ℕ,
        a (p^2-1) = R * a ((p^2-1)/q) ∧ a (p*(p-1)) = S * a (anchor p q*p) ∧
        R*L = S*H ∧ p^K < R ∧ p^K < S ∧ p^K < R.gcd S ∧
        R ∣ a (p-1)/a (anchor p q) := by
  filter_upwards [exceptional_bound D,quotient_large (K+2*D),eventually_ge_atTop 3]
    with p h hg hp3 hp H L hH hH' ha hb hc q hq
  obtain ⟨hd,hq'⟩ := (h hp H hH hH' ha hb).2.1 q hq
  obtain ⟨hq₀,he⟩ := mem_filter.mp hq
  let c := anchor p q
  have h₀ : q*c = p-1 := by
    rw [show c = (p-1)/q by simp [c,anchor,hd],Nat.mul_div_cancel' hd]
  have h₁ : q*(c*p) = p*(p-1) := by rw [← mul_assoc,h₀,mul_comm]
  have h₂ : q*((p^2-1)/q) = p^2-1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq₀)
  obtain ⟨R,hR⟩ := term_dvd (show (p^2-1)/q ∣ p^2-1 from ⟨q,by rw [mul_comm,h₂]⟩)
  obtain ⟨S,hS⟩ := term_dvd (show c*p ∣ p*(p-1) from ⟨q,by rw [mul_comm (c*p),h₁]⟩)
  rw [mul_comm _ R] at hR
  rw [mul_comm _ S] at hS
  have hi := exceptional_ratio hp hH hq hR hS hb hc
  have h₃ : p ≤ c*p := Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_left (by omega : 0 < q*c))
  have h₄ := h₃.trans (zero_shape hp.pos hH (quot_pos hq₀) hR hb he).1.le
  have h₅ := hg q _ hq' h₃
  have h₆ := hg q _ hq' h₄
  rw [h₁,hS] at h₅
  rw [h₂,hR] at h₆
  have h₇ := Nat.lt_of_mul_lt_mul_right h₆
  have h₈ := Nat.lt_of_mul_lt_mul_right h₅
  have h₉ := Nat.pow_le_pow_right hp.pos (show K ≤ K+2*D by omega)
  refine ⟨R,S,hR,hS,hi,h₉.trans_lt h₇,h₉.trans_lt h₈,?_,(zero_anchor hp hH hq₀ hR hb he).2⟩
  have hd' := Nat.gcd_pos_of_pos_left S (show 0 < R by omega)
  have ht : R/R.gcd S ∣ H := by
    apply (Nat.coprime_div_gcd_div_gcd hd').dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hd'
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),← mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right ..),← hi]
    exact dvd_mul_right ..
  have h₁₀ : R ≤ R.gcd S * p^(2*D) := by
    nth_rw 1 [← Nat.mul_div_cancel' (Nat.gcd_dvd_left R S)]
    exact Nat.mul_le_mul_left _ ((Nat.le_of_dvd hH ht).trans hH')
  rw [pow_add] at h₇
  exact Nat.lt_of_mul_lt_mul_right (h₇.trans_le h₁₀)

end A211384Bridge

#print axioms A211384Bridge.exceptional_quotients
