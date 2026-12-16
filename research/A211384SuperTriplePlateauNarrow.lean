import A211384SuperTriplePlateauMoreMeet
import A211384SuperTriplePlateauClose

/-!
# Extra growth from a divisor of the shifted prime

The smaller argument y controls the size of a divisor of p−1 even when
x is arbitrarily large compared with y. Use a second prime at the scale
of (p−1) times a smaller quotient, to charge that divisor explicitly.
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}

variable {D : ℕ}

theorem short_gain :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ y : ℕ in atTop, ∀ x : ℕ, y ≤ x → ∀ T : ℕ, 103*(x*y) ≤ 100*T →
      ∀ t : ℕ, 0 < t → t^D ≤ y →
        a t * (a x^2 * a y)^2 < a T^4 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp elementary
  obtain ⟨D,hD,hs⟩ := Shift.Close.shift_above (by decide : 0 < 2)
  refine ⟨2*D, by omega,?_⟩
  filter_upwards [hs,eventually_gt_atTop 1000000,eventually_ge_atTop N] with y hy ht hn
  intro x hx T hT
  obtain ⟨p,d,hp,hpx,hp₁,hd,hl,hh,hdiv⟩ := hy x hx
  have hd₂ := hd.two_le
  have hy₀ : 0 < y := (pow_pos hd.pos 2).trans_le hh
  let v := y/d+1
  let z := d*v
  let u := (p-1)*v
  have hz : y ≤ z := (Nat.lt_mul_div_succ y hd.pos).le
  have hw : 200*z ≤ 201*y := by
    unfold z v
    rw [mul_add, mul_one]
    have := Nat.mul_div_le y d
    nlinarith
  have hpz : p*z ≤ T := by
    have h₁ : 1000*p ≤ 1021*x := by omega
    nlinarith only [Nat.mul_le_mul h₁ hw,hT,Nat.zero_le (x*y)]
  have hdu : d*u ≤ T := by
    have hh₁ : (p-1)*z ≤ T := (Nat.mul_le_mul_right _ (Nat.sub_le ..)).trans hpz
    unfold z at hh₁
    rw [mul_left_comm] at hh₁
    exact hh₁
  have hu₀ : 0 < u := Nat.mul_pos (by omega : 0 < p-1) (Nat.succ_pos _)
  have hm := meet hp (by omega) hpx (hy₀.trans_le hz) hu₀ (dvd_mul_right ..)
    (Nat.mul_dvd_mul_right hdiv _) hpz
  intro t ht₀ ht₁
  have ht₂ : 2*t ≤ d := by
    rw [pow_mul] at ht₁
    have ht' : t^2 ≤ d := le_of_not_gt fun hh' =>
      (ht₁.trans hl).not_gt (Nat.pow_lt_pow_left hh' hD.ne')
    by_cases h : t = 1
    · omega
    nlinarith
  have hn₀ : N ≤ u := (show N ≤ p-1 by omega).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hu₁ : 2*(u*t) ≤ T := by
    rw [mul_comm u t,←mul_assoc]
    exact (Nat.mul_le_mul_right _ ht₂).trans hdu
  have hh₁ := (hN u hn₀ t ht₀).trans_le
    (Nat.pow_le_pow_left (increasing.monotone hu₁) _)
  have hT₀ := (Nat.mul_pos hp.pos (hy₀.trans_le hz)).trans_le hpz
  have hh₂ := (Nat.mul_le_mul_left _ (increasing.monotone hz)).trans hm
  calc
    _ ≤ a t * (a T * a u)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh₂ _)
    _ = a T^2 * (a u^2 * a t) := by ring
    _ < a T^2 * a T^2 :=
      Nat.mul_lt_mul_of_pos_left hh₁ (pow_pos (apos (by positivity)) _)
    _ = _ := by ring

theorem short_gain_power (k : ℕ) :
    ∀ᶠ y : ℕ in atTop, ∀ x : ℕ, y ≤ x → ∀ T : ℕ, 103*(x*y) ≤ 100*T →
      y^k * (a x^2 * a y) < a T^2 := by
  obtain ⟨D,hD,hs⟩ := short_gain
  obtain ⟨N,hN⟩ := eventually_atTop.mp (superpolynomial (2*D*k*2))
  filter_upwards [hs,eventually_gt_atTop ((N+2)^D)] with y hy ht
  intro x hx T hT
  have hh : ∃ t : ℕ, y < t^D := ⟨y+1,(Nat.lt_succ_self _).trans_le
    (Nat.le_self_pow hD.ne' _)⟩
  let v := Nat.find hh
  have hv : y < v^D := Nat.find_spec hh
  have hl : N+2 < v := lt_of_not_ge fun h =>
    (ht.trans hv).not_ge (Nat.pow_le_pow_left h _)
  have hu : (v-1)^D ≤ y := le_of_not_gt (Nat.find_min hh (show v-1<v by omega))
  have ht₀ := hy x hx T hT (v-1) (by omega) hu
  have h₁ : y < (v-1)^(2*D) := by
    rw [pow_mul]
    exact hv.trans_le (Nat.pow_le_pow_left (by nlinarith [Nat.sub_add_cancel (show 1 ≤ v by omega)]) _)
  have h₂ := Nat.pow_le_pow_left (Nat.pow_le_pow_left h₁.le k) 2
  rw [←pow_mul (v-1) (2*D) k, ←pow_mul (v-1)] at h₂
  have h₃ := h₂.trans (hN (v-1) (by omega)).le
  have h₄ := (Nat.mul_le_mul_right _ h₃).trans_lt ht₀
  rw [←mul_pow, show 4=2*2 by decide, pow_mul (a T)] at h₄
  exact lt_of_not_ge fun h => h₄.not_ge (Nat.pow_le_pow_left h _)

end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.short_gain
#print axioms SuperGrowth.Triple.Plateau.short_gain_power
