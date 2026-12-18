import A211384Track20AllPairs

/-!
# Product growth for powers of an arbitrary index before a first decrease
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
variable {g : ℕ}

theorem power_step (hd : 27≤d) (he : ¬Decrease N) (hl : d^(m+2)≤N) :
    2*a (d-1)*a (d^(m+1))<a (d^(m+2)) := by
  have h₀ : d≤d^(m+1) := Nat.le_self_pow (by omega) _
  rw [pow_succ' d (m+1)] at hl ⊢
  apply mixed_gain hd (by omega) he hl _ (by omega)
  exact or_iff_not_imp_left.mpr fun h hx => h (Nat.prime_two.dvd_of_dvd_pow hx)

theorem power_gain (hd : 27≤d) (he : ¬Decrease N) (hl : d^(m+2)≤N) :
    (2*a (d-1))^(m+1)*a d<a (d^(m+2)) := by
  induction m with
  | zero => simpa using power_step (m:=0) hd he hl
  | succ m ih =>
    have h₀ := ih ((Nat.pow_le_pow_right (by omega : 0<d) (Nat.le_succ (m+2))).trans hl)
    have h₁ := Nat.mul_le_mul_left (2*a (d-1)) h₀.le
    rw [←mul_assoc,←pow_succ'] at h₁
    exact h₁.trans_lt (power_step hd he hl)

theorem power_decrease (hd : 27≤d) (hl : d^(m+2)≤n)
    (hg : g=a d-a (d-1)) (hs : g^(m+1)*a n≤a d^(m+2)) :
    Decrease (d^(m+2)) := by
  by_contra he
  have h₀ := gap_compare (by omega : 3≤d)
  rw [←hg,mul_comm _ g] at h₀
  have h₁ := Nat.mul_le_mul_right (a d) (Nat.pow_le_pow_left h₀.le (m+1))
  rw [mul_pow,mul_assoc,←pow_succ] at h₁
  have h₂ := (power_gain hd he le_rfl).trans_le (increasing.monotone hl)
  have := increasing (show d-1<d by omega)
  have h₃ := Nat.mul_lt_mul_of_pos_left h₂ (Nat.pow_pos (n:=m+1) (by omega : 0<g))
  exact h₃.not_ge (hs.trans h₁)

end A211384Track20
#print axioms A211384Track20.power_step
#print axioms A211384Track20.power_gain
#print axioms A211384Track20.power_decrease
