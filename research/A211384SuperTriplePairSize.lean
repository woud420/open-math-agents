import A211384SuperTriplePairAll

/-!
# The recovered quotients grow even at a drop with only one prime divisor
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace PairWindow

theorem all_large (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, Q 2 n=2 → 2<Q 2 (n-1) →
      ∀ p, Nat.Prime p → p∣n → C < row n p := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (above_two (4*C) 4 1 (by decide) (by decide))
  filter_upwards [eventually_ge_atTop (2*T),eventually_ge_atTop 3] with n ht hn hv hw p hp hd
  have hl := hT (n/2) (by omega) (2*n) (by omega)
  have hi := increasing.monotone (Nat.div_le_div_left hp.two_le (by decide : 0<2) :
    n/p ≤ n/2)
  have hm := ((Nat.mul_le_mul_left (4*C) hi).trans_lt hl).trans_le (two_m hn hv hw)
  rw [←(split hn hp hd).1,mul_assoc] at hm
  exact lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_left hm (by decide)) (Nat.zero_le _)

theorem another (hn : 3≤N) (h : ∀ p, Nat.Prime p → p∣N → 1<row N p)
    (hp : p.Prime) (hd : p∣N) : ∃ q, Nat.Prime q ∧ q∣N ∧ p≠q := by
  by_contra! hf
  apply (h p hp hd).ne'
  apply all_divide hn
  intro q hq ht
  rw [hf q hq ht]

theorem three (hb : 0<B) :
    ∀ᶠ n : ℕ in atTop, Q 2 n=2 → 2<Q 2 (n-1) → ¬Failure (2*n) B →
      ∃ p q r, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p∣n ∧ q∣n ∧ r∣n ∧
        p≠q ∧ p≠r ∧ q≠r := by
  filter_upwards [all_large 1,simultaneous hb 1,eventually_ge_atTop 3] with n h hs hn hv hw he
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : n≠1)
  obtain ⟨q,hq,ht,hne⟩ := another hn (h hv hw) hp hd
  obtain ⟨r,hr,hu,h₁,h₂⟩ := (hs hv hw he).2.2.1 p q hp hd hq ht hne
  exact ⟨p,q,r,hp,hq,hr,hd,ht,hu,hne,h₁.symm,h₂.symm⟩

end PairWindow

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.PairWindow.all_large
#print axioms SuperGrowth.Triple.PairWindow.three
