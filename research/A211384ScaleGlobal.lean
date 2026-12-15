import A211384ScaleProngGrowth

/-!
# Uniform superpolynomial growth for separated indices

For every C,A,k the inequality d b ≤ C n forces A d^k a(b) < a(n)
once d is sufficiently large, independently of b. This also gives
a superpolynomial lower bound for the increment across an arbitrary
interval of length at least d b, even far from the origin.
-/

namespace A211384Scale
open Filter OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem uniform_growth (A k C : ℕ) (hC : 0<C) :
    ∀ᶠ d : ℕ in atTop, ∀ b n : ℕ, 0<b → d*b≤C*n → A*d^k*a b < a n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (above_ratio (A*(6*C)^k) k 1 (by decide))
  filter_upwards [eventually_ge_atTop (4*C),eventually_ge_atTop (C*(2*N))]
    with d hd hd' b n hb hn
  have h₀ : 4*b≤n := by
    apply Nat.le_of_mul_le_mul_left _ hC
    rw [←mul_assoc,mul_comm C 4]
    exact (Nat.mul_le_mul_right b hd).trans hn
  have h₁ : 2*N≤n := Nat.le_of_mul_le_mul_left
    (hd'.trans ((Nat.le_mul_of_pos_right d hb).trans hn)) hC
  have h₂ : d ≤ 6*C*(n/2/b) := by
    have h₃ := Nat.lt_div_mul_add (a:=n/2) hb
    have h₄ := Nat.div_pos (show b≤n/2 by omega) hb
    have h₅ := Nat.le_mul_of_pos_left b h₄
    apply Nat.le_of_mul_le_mul_right _ hb
    rw [mul_comm 6 C,mul_assoc,mul_assoc]
    exact hn.trans (Nat.mul_le_mul_left _ (by omega))
  calc
    _ ≤ A*(6*C*(n/2/b))^k*a b := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ _))
    _ = A*(6*C)^k*(n/2/b)^k*a b := by rw [mul_pow,←mul_assoc]
    _ < a (2*(n/2)) := hN _ (by omega) b (by omega)
    _ ≤ a n := increasing.monotone (by omega)

theorem interval_bound {F C d : ℕ} (hC : 0<C) (hd : 2*C≤d)
    (hg : ∀ b n : ℕ, 0<b → d*b≤3*C*n → F*a b < a n)
    (b x y : ℕ) (hb : 0<b) (hy : d*b≤C*(y-x)) : a x+F*a b < a y := by
  have h₀ : 2*b≤y-x := by
    apply Nat.le_of_mul_le_mul_left _ hC
    rw [←mul_assoc,mul_comm C]
    exact (Nat.mul_le_mul_right b hd).trans hy
  let m := (y-x)/2
  have hm : 0<m := by unfold m;omega
  have h₁ := hg b m hb (hy.trans (by
    rw [mul_comm 3 C,mul_assoc]
    exact Nat.mul_le_mul_left _ (by unfold m;omega)))
  let t := x/m+1
  have h₂ : x<t*m := by simpa only [t,add_mul,one_mul] using Nat.lt_div_mul_add (a:=x) hm
  have h₃ : (t+1)*m ≤ y := by
    have := Nat.div_mul_le_self x m
    unfold t
    rw [add_mul,add_mul,one_mul]
    unfold m at *
    omega
  have h₄ := increasing (Nat.mul_lt_mul_of_pos_right (show t<t+1 by omega) hm)
  have h₅ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₄)
    (Nat.dvd_sub (term_dvd (dvd_mul_left m (t+1))) (term_dvd (dvd_mul_left m t)))
  have h₆ := increasing h₂
  have h₇ := increasing.monotone h₃
  omega

theorem global_interval (A k C : ℕ) (hC : 0<C) :
    ∀ᶠ d : ℕ in atTop, ∀ b x y : ℕ, 0<b → d*b≤C*(y-x) →
      a x+A*d^k*a b < a y := by
  filter_upwards [uniform_growth A k (3*C) (by omega),eventually_ge_atTop (2*C)]
    with d hg hd
  exact interval_bound hC hd hg

end A211384Scale
#print axioms A211384Scale.uniform_growth
#print axioms A211384Scale.global_interval
