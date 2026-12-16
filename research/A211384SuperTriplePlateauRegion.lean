import A211384SuperTriplePlateauCube
import A211384SuperTriplePrimeBlocks

/-!
# Uniform lower bound for logarithmic growth on scales near x^(3/2)

The coefficient ((D+2)/D)^3 can be taken arbitrarily close to one.
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}

variable {D : ℕ}

theorem witness (hd : 0 < D) :
    ∀ᶠ x : ℕ in atTop, ∃ p : ℕ,
      p.Prime ∧ 3 ≤ p ∧ x ≤ p^2 ∧ D^6 * (p^2*(p+1))^2 ≤ (D+2)^6 * x^3 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (prime_cell hd)
  filter_upwards [eventually_ge_atTop ((D*N + D*(D+2) + 3)^2)] with x hx
  let s := Nat.sqrt x
  have hs : D*N + D*(D+2) + 3 ≤ s := Nat.le_sqrt.mpr (by rwa [← sq])
  have hn : N ≤ s / D := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; omega)
  obtain ⟨p,hp,hl,hu⟩ := hN (s/D+1) (by omega)
  have hs' : s < p := (Nat.lt_mul_div_succ s hd).trans hl
  refine ⟨p,hp,by omega,?_,?_⟩
  · by_contra! h
    have : p ≤ s := Nat.le_sqrt.mpr (by rw [← sq]; exact h.le)
    omega
  have hh : D*(p+1) ≤ (D+2)*s := by
    have hw := Nat.mul_le_mul_left D hu
    rw [mul_left_comm, mul_add, mul_one] at hw
    have hw' := hw.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_div_le s D) D))
    rw [mul_add, mul_one]
    nlinarith only [hs,hw']
  calc
    _ ≤ D^6 * ((p+1)^2*(p+1))^2 := by gcongr; omega
    _ = (D*(p+1))^6 := by ring
    _ ≤ ((D+2)*s)^6 := Nat.pow_le_pow_left hh _
    _ = (D+2)^6 * (s^2)^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show s^2 ≤ x by rw [sq]; exact Nat.le_sqrt.mp (le_refl s)) _)

theorem all_large (hd : 0 < D) :
    ∀ᶠ y : ℕ in atTop, ∀ x : ℕ, (D+2)^6*x^3 ≤ D^6*y^2 → a x^5 < a y^4 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (witness hd)
  filter_upwards [eventually_gt_atTop (a N ^ 5)] with y hy
  intro x hx
  by_cases hnx : N ≤ x
  · obtain ⟨p,hp,ht,hl,hu⟩ := hN x hnx
    have hs : (p^2*(p+1))^2 ≤ y^2 := Nat.le_of_mul_le_mul_left (hu.trans hx) (pow_pos hd _)
    have hz : p^2*(p+1) ≤ y := le_of_not_gt fun h =>
      hs.not_gt (Nat.pow_lt_pow_left h (by decide))
    exact ((Nat.pow_le_pow_left (increasing.monotone hl) 5).trans_lt (fifth hp ht)).trans_le
      (Nat.pow_le_pow_left (increasing.monotone hz) 4)
  exact ((Nat.pow_le_pow_left (increasing.monotone (le_of_not_ge hnx)) 5).trans_lt hy).trans_le
    ((increasing.id_le y).trans (Nat.le_self_pow (by decide) _))

theorem region :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 2*m^3 ≤ 7*n^2 → a m^5 < a (2*n)^4 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (all_large (by decide : 0 < 100))
  filter_upwards [eventually_ge_atTop N] with n hn
  intro m hm
  apply hN (2*n) (by omega)
  rw [mul_pow]
  norm_num
  omega

end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.all_large
#print axioms SuperGrowth.Triple.Plateau.region
