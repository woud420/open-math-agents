import A211384SuperTriplePlateauMoreMeet

/-!
# Products on the two input scales

For x and y with comparable logarithms, the index 2xy satisfies
a lower bound with exponents one at x and one half at y.
There is a fixed positive gain in the logarithm of a(2xy).
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}

variable {D R : ℕ}

theorem factor (hR : 0 < R) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, x ≤ y^R → y ≤ x^R →
      ∃ u : ℕ, u^(D+1) ≤ (2*(x*y))^D ∧ a x^2 * a y ≤ a (2*(x*y)) * a u := by
  obtain ⟨F,hF,hs⟩ := Shift.shift_scale (by omega : 0 < 2*R)
  refine ⟨F*(R+2), by positivity,?_⟩
  filter_upwards [hs,eventually_gt_atTop 10] with x hx ht
  intro y hy hxy
  obtain ⟨p,d,hp,hpx,hp₁,hd,hl,hu,hdiv⟩ := hx
  rw [pow_mul] at hu
  have hh : d^2 ≤ y := le_of_not_gt fun h =>
    (hu.trans hy).not_gt (Nat.pow_lt_pow_left h hR.ne')
  have hd₂ := hd.two_le
  have hy₀ : 0 < y := (pow_pos hd.pos 2).trans_le hh
  let v := y/d+1
  let z := d*v
  let u := (p-1)*v
  have hz : y ≤ z := (Nat.lt_mul_div_succ y hd.pos).le
  have hw : 2*z ≤ 3*y := by
    unfold z v
    rw [mul_add, mul_one]
    have := Nat.mul_div_le y d
    nlinarith
  have hpz : p*z ≤ 2*(x*y) := by
    have h₁ : 3*p ≤ 4*x := by omega
    nlinarith only [Nat.mul_le_mul h₁ hw]
  have hdu : d*u ≤ 2*(x*y) := by
    have hh₁ : (p-1)*z ≤ 2*(x*y) := (Nat.mul_le_mul_right _ (Nat.sub_le ..)).trans hpz
    unfold z at hh₁
    rw [mul_left_comm] at hh₁
    exact hh₁
  have hu₀ : 0 < u := Nat.mul_pos (by omega : 0 < p-1) (Nat.succ_pos _)
  refine ⟨u,?_,(Nat.mul_le_mul_left _ (increasing.monotone hz)).trans ?_⟩
  · have hr : 2*(x*y) ≤ d^(F*(R+2)) := by
      rw [pow_mul]
      apply le_trans _ (Nat.pow_le_pow_left hl (R+2))
      rw [pow_succ',pow_succ']
      exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hxy)
    have hu' := (Nat.le_mul_of_pos_left u hd.pos).trans hdu
    rw [pow_succ']
    exact (Nat.mul_le_mul_right _ (hu'.trans hr)).trans
      (by rw [←mul_pow]; exact Nat.pow_le_pow_left hdu _)
  exact meet hp (by omega) hpx (hy₀.trans_le hz) hu₀ (dvd_mul_right ..)
    (Nat.mul_dvd_mul_right hdiv _) hpz

theorem product (hR : 0 < R) :
    ∃ E : ℕ, 0 < E ∧ ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, x ≤ y^R → y ≤ x^R →
      (a x^2 * a y)^(E+1) < a (2*(x*y))^(2*E+1) := by
  obtain ⟨D,_,hs⟩ := factor hR
  obtain ⟨E,hE,hw⟩ := Walk.scales D
  obtain ⟨N,hN⟩ := eventually_atTop.mp hw
  refine ⟨E,hE,?_⟩
  filter_upwards [hs,eventually_ge_atTop N,eventually_gt_atTop 0] with x hx hn hx₀
  intro y hy hxy
  obtain ⟨u,hu,hd⟩ := hx y hy hxy
  have hy₀ : 0 < y := by
    by_contra! h
    rw [show y=0 by omega,zero_pow hR.ne'] at hy
    omega
  have ht : N ≤ 2*(x*y) := hn.trans ((Nat.le_mul_of_pos_right _ hy₀).trans (by omega))
  have hl := Nat.pow_le_pow_left hd (E+1)
  rw [mul_pow (a (2*(x*y))) (a u)] at hl
  rw [show 2*E+1=E+1+E by omega,pow_add (a (2*(x*y)))]
  exact hl.trans_lt (Nat.mul_lt_mul_of_pos_left (hN _ ht _ hu) (pow_pos (apos (by positivity)) _))

end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.product
