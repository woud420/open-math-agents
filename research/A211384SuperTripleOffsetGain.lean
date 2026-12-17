import A211384SuperTripleOffsetNarrow

/-!
# A product estimate with arbitrarily small fixed dilation loss
-/
namespace SuperGrowth.Triple.Offset
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 4000000
variable {p q x y d m n k u v C A D t : ℕ}

open Plateau

theorem ratio_goal (hk : 0<k) (hp : (6*k)*p≤(6*k+2)*x)
    (hm : (6*k)*m≤(6*k+1)*y) (hn : (k+1)*(x*y)≤k*n) : p*m≤n := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<(6*k)^2 by positivity)
  calc
    _ = (6*k*p)*(6*k*m) := by ring
    _ ≤ _ := Nat.mul_le_mul hp hm
    _ = (6*k+2)*(6*k+1)*(x*y) := by ring
    _ ≤ 36*k*(k+1)*(x*y) := Nat.mul_le_mul_right _ (by nlinarith)
    _ ≤ (6*k)^2*n := by rw [mul_assoc]; exact (Nat.mul_le_mul_left (36*k) hn).trans_eq (by ring)

theorem ratio_gain (hk : 0<k) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ y : ℕ in atTop, ∀ x : ℕ, y ≤ x →
      ∀ n : ℕ, (k+1)*(x*y)≤k*n → ∀ t : ℕ, 0 < t → t^D ≤ y →
        a t * (a x^2 * a y)^2 < a n^4 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp elementary
  obtain ⟨D,hD,hs⟩ := narrow_shift (by omega : 0<6*k) (by decide : 0 < 2)
  refine ⟨2*D, by omega,?_⟩
  filter_upwards [hs,eventually_gt_atTop ((6*k)^2),eventually_ge_atTop N] with y hy ht hn
  intro x hx n hxy
  obtain ⟨p,d,hp,hpx,hp₁,hd,hl,hh,hdiv⟩ := hy x hx
  have hd₂ := hd.two_le
  have hy₀ : 0 < y := (pow_pos hd.pos 2).trans_le hh
  let v := y/d+1
  let z := d*v
  let u := (p-1)*v
  have hz : y ≤ z := (Nat.lt_mul_div_succ y hd.pos).le
  have hw : (6*k)*z ≤ (6*k+1)*y := by
    unfold z v
    rw [mul_add, mul_one,mul_add,add_mul,one_mul]
    have hj : 6*k*d≤y := by
      rcases le_total d (6*k) with h|h
      · exact (Nat.mul_le_mul_left _ h).trans (by rw [←sq];exact ht.le)
      exact (Nat.mul_le_mul_right _ h).trans (by rw [←sq];exact hh)
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_div_le y d)) hj
  have hpz := ratio_goal hk hp₁ hw hxy
  have hn' := (Nat.mul_pos hp.pos (hy₀.trans_le hz)).trans_le hpz
  have hdu : d*u ≤ n := by
    have hh₁ : (p-1)*z ≤ n := (Nat.mul_le_mul_right _ (Nat.sub_le ..)).trans hpz
    unfold z at hh₁
    rw [mul_left_comm] at hh₁
    exact hh₁
  have hu₀ : 0 < u := Nat.mul_pos (by omega : 0 < p-1) (Nat.succ_pos _)
  have hyd := Nat.le_self_pow (by decide : (2:ℕ)≠0) d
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
  have hu₁ : 2*(u*t) ≤ n := by
    rw [mul_comm u t,←mul_assoc]
    exact (Nat.mul_le_mul_right _ ht₂).trans hdu
  have hh₁ := (hN u hn₀ t ht₀).trans_le
    (Nat.pow_le_pow_left (increasing.monotone hu₁) _)
  have hx₀ := hy₀.trans_le hx
  have hh₂ := (Nat.mul_le_mul_left _ (increasing.monotone hz)).trans hm
  calc
    _ ≤ a t * (a n * a u)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh₂ _)
    _ = a n^2 * (a u^2 * a t) := by ring
    _ < a n^2 * a n^2 :=
      Nat.mul_lt_mul_of_pos_left hh₁ (pow_pos (apos (by positivity)) _)
    _ = _ := by ring

end SuperGrowth.Triple.Offset
#print axioms SuperGrowth.Triple.Offset.ratio_goal
#print axioms SuperGrowth.Triple.Offset.ratio_gain
