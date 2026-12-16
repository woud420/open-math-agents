import A211384SuperTriplePlateauNarrow
import A211384SuperTriplePlateauDense

/-!
# Growth on each lower interval underlying the interior comparisons

Write n=p·x. For large p and x, every pair s,t with
1.7p < s ≤ 1.8p and 1.7n < std < 1.91n admits a bound on
the rise from x through td, with a full factor a(s) saved after
squaring and an additional arbitrary power of min(x,p).
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}


open PairWindow
variable {s T u v B K : ℕ}

theorem short_both (k : ℕ) :
    ∃ P : ℕ, 0<P ∧ ∀ x y T : ℕ, P ≤ x → P ≤ y →
      103*(x*y) ≤ 100*T → min x y ^ k * (a x^2 * a y) < a T^2 := by
  obtain ⟨P,hP⟩ := eventually_atTop.mp (short_gain_power k)
  refine ⟨P+1,by omega,?_⟩
  intro x y T hx hy ht
  rcases le_total y x with hh|hh
  · rw [min_eq_right hh]
    exact hP _ (by omega) _ hh _ ht
  rw [min_eq_left hh]
  have h := hP x (by omega) _ hh T (by rwa [mul_comm y])
  apply lt_of_le_of_lt _ h
  apply Nat.mul_le_mul_left
  rw [sq,sq]
  calc
    _ = a x*a y*a x := by ring
    _ ≤ a y*a y*a x := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (increasing.monotone hh))

theorem value_interval (k : ℕ) :
    ∃ P : ℕ, 0<P ∧ ∀ n p : ℕ, P ≤ p → P ≤ n/p → p.Prime → p ∣ n →
      Q 2 n = 2 → 2 < Q 2 (n-1) →
      ∀ s u : ℕ, p ≤ s → n/p ≤ u → 103*(s*u) ≤ 200*n →
        min (n/p) p ^ k * (a u^2 * a s) < (4*row n p*a (n/p))^2 := by
  obtain ⟨P,hP,hs⟩ := short_both k
  refine ⟨P+3,by omega,?_⟩
  intro n p hp₀ hx hp hd hv hw s u hs₀ hu ht
  have h₀ := (Nat.le_mul_of_pos_right p (by omega : 0<n/p))
  rw [Nat.mul_div_cancel' hd] at h₀
  have hn : 3 ≤ n := by omega
  have h₁ := hs u s (2*n) (by omega) (by omega)
    (by rw [mul_comm u];omega)
  have h₂ := two_m hn hv hw
  rw [←(PairWindow.split hn hp hd).1,←mul_assoc] at h₂
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (min_le_min hu hs₀) _)).trans_lt (h₁.trans_le (Nat.pow_le_pow_left h₂ _))

theorem rise (k : ℕ) :
    ∃ P : ℕ, 0<P ∧ ∀ n p : ℕ, P ≤ p → P ≤ n/p → p.Prime → p ∣ n →
      Q 2 n = 2 → 2 < Q 2 (n-1) →
      ∀ s u : ℕ, 17*p < 10*s → 5*s ≤ 9*p → 100*(s*u) < 191*n →
        min (n/p) p ^ k * (a (max (n/p) u)^2 * a s) < (4*row n p*a (n/p))^2 := by
  obtain ⟨P,hP,hs⟩ := value_interval k
  refine ⟨P,hP,?_⟩
  intro n p hp₀ hx hp hd hv hw s u h₁ hh h₂
  refine (hs n p hp₀ hx hp hd hv hw s _ (by omega) (le_max_left ..) ?_)
  rcases le_total (n/p) u with h|h
  · rw [max_eq_right h]
    omega
  rw [max_eq_left h]
  have hu := Nat.mul_le_mul_right (n/p) hh
  rw [mul_assoc 9, Nat.mul_div_cancel' hd,mul_assoc] at hu
  omega

end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.value_interval
#print axioms SuperGrowth.Triple.Plateau.rise
