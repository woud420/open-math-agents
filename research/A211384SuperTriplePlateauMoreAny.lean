import A211384SuperTriplePlateauMoreMeet

/-!
# Product bounds for arbitrarily disparate factors

Use the smaller factor y to select d, even when x is much larger.
The multiplier d itself already yields a gain of polynomial size in y.
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}

open PairWindow
variable {D : ℕ}

theorem uniform_factor :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ y : ℕ in atTop, ∀ x : ℕ, y ≤ x →
      ∃ d : ℕ, y ≤ d^D ∧ d*(a x^2 * a y) ≤ a (2*(x*y))^2 := by
  obtain ⟨D,hD,hs⟩ := Shift.shift_above (by decide : 0 < 2)
  refine ⟨D,hD,?_⟩
  filter_upwards [hs,eventually_gt_atTop 10] with y hy ht
  intro x hx
  obtain ⟨p,d,hp,hpx,hp₁,hd,hl,hh,hdiv⟩ := hy x hx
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
  have hm := meet hp (by omega) hpx (hy₀.trans_le hz) hu₀ (dvd_mul_right ..)
    (Nat.mul_dvd_mul_right hdiv _) hpz
  have hn := (Walk.dilate hu₀ d).trans (increasing.monotone hdu)
  refine ⟨d,hl,?_⟩
  calc
    _ ≤ d*(a (2*(x*y))*a u) := Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_left _ (increasing.monotone hz)).trans hm)
    _ = a (2*(x*y))*(d*a u) := by ring
    _ ≤ _ := by rw [sq];exact Nat.mul_le_mul_left _ hn

theorem uniform_row :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ p : ℕ in atTop, ∀ n : ℕ, p.Prime → p ∣ n → p^2 ≤ n →
      Q 2 n = 2 → 2 < Q 2 (n-1) → p*a p^D ≤ (4*row n p)^(2*D) := by
  obtain ⟨D,hD,hs⟩ := uniform_factor
  refine ⟨D,hD,?_⟩
  filter_upwards [hs,eventually_gt_atTop 2] with p hh ht
  intro n hp hd hw hv hu
  have hl : p ≤ n/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [←sq])
  obtain ⟨d,h₁,h₂⟩ := hh (n/p) hl
  rw [mul_comm (n/p),Nat.mul_div_cancel' hd] at h₂
  have hn : 3 ≤ n := by nlinarith
  have ha := two_m hn hv hu
  rw [← (PairWindow.split hn hp hd).1,←mul_assoc] at ha
  have hb := h₂.trans (Nat.pow_le_pow_left ha 2)
  rw [mul_pow, mul_left_comm d, mul_comm ((4*row n p)^2)] at hb
  have hs' := Nat.le_of_mul_le_mul_left hb (pow_pos (apos (hp.pos.trans_le hl)) _)
  rw [pow_mul]
  exact (Nat.mul_le_mul_right _ h₁).trans (by rw [← mul_pow];exact Nat.pow_le_pow_left hs' _)

theorem prime_growth (k : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ n : ℕ, p.Prime → p ∣ n → p^2 ≤ n →
      Q 2 n = 2 → 2 < Q 2 (n-1) → p^k < row n p := by
  obtain ⟨D,hD,hs⟩ := uniform_row
  filter_upwards [hs,superpolynomial ((1+k)*2),eventually_ge_atTop 4] with p hh ht hg
  intro n hp hd hw hv hu
  have h := hh n hp hd hw hv hu
  have hl : (4*p^k)^2 < a p := by
    rw [pow_mul,pow_add,pow_one] at ht
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hg) _).trans_lt ht
  have hz := (Nat.pow_lt_pow_left hl hD.ne').trans_le
    ((Nat.le_mul_of_pos_left _ hp.pos).trans h)
  rw [←pow_mul] at hz
  exact lt_of_not_ge fun he => hz.not_ge (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ he) _)

end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.uniform_factor
#print axioms SuperGrowth.Triple.Plateau.uniform_row
#print axioms SuperGrowth.Triple.Plateau.prime_growth
