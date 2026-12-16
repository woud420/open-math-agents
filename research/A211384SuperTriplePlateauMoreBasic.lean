import A211384SuperTriplePlateauBridge
import A211384SuperTriplePairRows
import A211384SuperTriplePrimeBlocks

/-!
# Uniform lower bounds on every multiplier

Use a prime p in (x,2x] and the coprime terms a(p) and a(p−1).
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}

open PairWindow
variable {z u v b : ℕ}

theorem meet (hp : p.Prime) (ht : 3 ≤ p) (hm : m < p)
    (hz : 0 < z) (hu : 0 < u) (h₁ : p-1 ∣ u) (h₂ : z ∣ u) (h₃ : p*z ≤ y) :
    a m^2 * a z ≤ a y * a u := by
  have hx := OMA.A211384.prime_increment p ht hp
  have hc : (a p).Coprime (a (p-1)) := by
    rw [hx, Nat.coprime_self_add_left]; exact Nat.coprime_one_left _
  have hl := Nat.le_of_dvd (apos (Nat.mul_pos hp.pos hz))
    (Nat.lcm_dvd (term_dvd (dvd_mul_right p z)) (term_dvd (dvd_mul_left z p)))
  have hr := Nat.le_of_dvd (apos hu) (Nat.lcm_dvd (term_dvd h₁) (term_dvd h₂))
  have hd := overlap (a p) (a (p-1)) (a z)
  rw [hc.gcd_eq_one,one_mul] at hd
  have hh := Nat.mul_le_mul (Nat.le_of_dvd (apos hz) hd)
    (Nat.mul_le_mul (hl.trans (increasing.monotone h₃)) hr)
  rw [mul_mul_mul_comm, Nat.gcd_mul_lcm, Nat.gcd_mul_lcm] at hh
  have h₀ : a m^2 ≤ a p * a (p-1) := by
    rw [sq]
    exact Nat.mul_le_mul (increasing.monotone hm.le) (increasing.monotone (by omega))
  apply Nat.le_of_mul_le_mul_right _ (apos hz)
  calc
    _ ≤ (a p * a (p-1)) * a z * a z :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₀)
    _ = a p * a z * (a (p-1) * a z) := by ring
    _ ≤ _ := hh.trans_eq (by ring)


theorem elementary :
    ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, 0 < y →
      a x^2 * a y < a (2*(x*y))^2 := by
  filter_upwards [prime_cell (by decide : 0 < 1),eventually_ge_atTop 2] with x hx ht
  intro y hy
  obtain ⟨p,hp,hl,hu⟩ := hx
  rw [one_mul] at hl
  have hv : p*y ≤ 2*(x*y) := by rw [←mul_assoc]; exact Nat.mul_le_mul_right _ hu
  have hw := (Nat.mul_lt_mul_of_pos_right (by omega : p-1 < p) hy).trans_le hv
  have h := meet hp (by omega) hl hy (Nat.mul_pos (by omega : 0 < p-1) hy)
    (dvd_mul_right ..) (dvd_mul_left ..) hv
  rw [sq (a (2*(x*y)))]
  exact h.trans_lt (Nat.mul_lt_mul_of_pos_left (increasing hw) (apos (by positivity)))

theorem multiplier (k C : ℕ) :
    ∀ᶠ y : ℕ in atTop, ∀ x : ℕ, 0 < x → C*y^k * a x < a (2*(x*y)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp elementary
  filter_upwards [superpolynomial ((1+k)*2),superpolynomial (k+1),
    eventually_gt_atTop 0,eventually_ge_atTop C,eventually_ge_atTop (C*a N)]
    with y hh hl hy hc ht
  intro x hx
  by_cases hn : N ≤ x
  · have hs : (C*y^k)^2 < a y := by
      rw [pow_mul,pow_add,pow_one] at hh
      exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hc) _).trans_lt hh
    have hb := (Nat.mul_le_mul_left _ hs.le).trans_lt (hN _ hn y hy)
    rw [←mul_pow,mul_comm (a x)] at hb
    exact lt_of_not_ge fun he => hb.not_ge (Nat.pow_le_pow_left he _)
  have h₁ := (Nat.mul_le_mul_left C (increasing.monotone (le_of_not_ge hn))).trans ht
  have h₂ : y ≤ 2*(x*y) := (Nat.le_mul_of_pos_left _ hx).trans (by omega)
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ h₁).trans_lt (by
    rw [←pow_succ']
    exact hl.trans_le (increasing.monotone h₂))

theorem every_row (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → p ∣ n →
      Q 2 n = 2 → 2 < Q 2 (n-1) → p^k < row n p := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (multiplier k 4)
  have hb : ∀ᶠ n : ℕ in atTop, ∀ p : Fin N, p.val.Prime → p.val ∣ n →
      Q 2 n = 2 → 2 < Q 2 (n-1) → p.val^k < row n p.val := by
    apply eventually_all.mpr
    intro p
    by_cases hp : p.val.Prime
    swap
    · exact Eventually.of_forall fun _ h => (hp h).elim
    obtain ⟨U,hU⟩ := eventually_atTop.mp
      (above_two (4*p.val^k) (2*p.val) 1 (by decide) (by have := hp.two_le; omega))
    filter_upwards [eventually_ge_atTop (U*p.val), eventually_ge_atTop 3] with n hn ht
    intro _ hd hv hw
    have hs := hU (n/p.val) ((Nat.le_div_iff_mul_le hp.pos).mpr hn) (2*n)
      (by rw [mul_assoc,Nat.mul_div_cancel' hd,one_mul])
    have hu := two_m ht hv hw
    rw [←(PairWindow.split ht hp hd).1, ←mul_assoc] at hu
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right (hs.trans_le hu))
  filter_upwards [hb,eventually_ge_atTop 3] with n h ht
  intro p hp hd hv hw
  by_cases hn : p < N
  · exact h ⟨p,hn⟩ hp hd hv hw
  have hs := hN p (by omega) (n/p) (Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos)
  rw [mul_comm (n/p), Nat.mul_div_cancel' hd] at hs
  have hu := two_m ht hv hw
  rw [←(PairWindow.split ht hp hd).1, ←mul_assoc] at hu
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right (hs.trans_le hu))

end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.multiplier
#print axioms SuperGrowth.Triple.Plateau.every_row
