import A211384Dual18Binary

/-!
# Two large individual losses at the 4,5,6 triple

If the earlier binary ratio has not fallen below one third,
every prime divisor of the triple above seven has a doubling
quotient at most 18, and at least two exceed 2500000.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}

theorem prime_option
    (hp : p.Prime) (hq : q.Prime) (hp₀ : 3≤p) (hq₀ : 3≤q)
    (hl : p*q<d) (he : ¬BinaryLoss (2*d)) (hu : mult 2 (p*q)≤6) :
    mult 2 p ≤ 18 ∧ (p<155 ∨ 2500000<p) := by
  have hp' : ¬2∣p := by have := hp.eq_two_or_odd;omega
  have hq' : ¬2∣q := by have := hq.eq_two_or_odd;omega
  have hh := binary_bound hp.one_lt hq.one_lt hp' hq' hl he
  have h₀ := prime_multiple hq hq₀
  have h₁ := mult_lower hq.pos 2
  have h₂ := Nat.mul_le_mul_left (mult 2 p) (show 3≤ mult 2 q by omega)
  refine ⟨by omega,?_⟩
  by_contra! h
  have h₃ := initial_forty h.1 h.2
  rw [mult_eq] at h₃
  have := Nat.lt_of_mul_lt_mul_right h₃
  omega

theorem Triple.binary (h : Triple p q r) (hf : A211384Jump17.Failure 2 8 4 (p*q*r))
    (he : ¬BinaryLoss (2*(p*q*r))) :
    mult 2 p≤18 ∧ mult 2 q≤18 ∧ mult 2 r≤18 ∧
    ((2500000<p ∧ 2500000<q) ∨ (2500000<p ∧ 2500000<r) ∨ (2500000<q ∧ 2500000<r)) ∧
    ((mult 2 p=6 ∧ mult 2 q=6) ∨ (mult 2 p=6 ∧ mult 2 r=6) ∨
      (mult 2 q=6 ∧ mult 2 r=6) ∨
      (2500000<p ∧ 2500000<q ∧ r≤7 ∧
        ((mult 2 p=6 ∧ mult 2 q=9) ∨ (mult 2 p=9 ∧ mult 2 q=6)))) := by
  obtain ⟨hp,hq,hr,hp₀,hq₀,hr₀,_,_,_,hx,hy,hv,hw,_⟩ := h
  have hx' : q*r<p*q*r := by
    rw [mul_assoc]
    simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.mul_pos hq.pos hr.pos)
  have hy' : p*r<p*q*r := by
    rw [mul_right_comm]
    simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt (Nat.mul_pos hp.pos hr.pos)
  have hv' : p*q<p*q*r := by
    simpa using Nat.mul_lt_mul_of_pos_left hr.one_lt (Nat.mul_pos hp.pos hq.pos)
  have hh (x y : ℕ) (h₀ : 2500000<x*y) (h₁ : x<155 ∨ 2500000<x)
      (h₂ : y<155 ∨ 2500000<y) : 2500000<x ∨ 2500000<y := by
    by_contra! ht
    have := Nat.mul_le_mul (show x≤155 by omega) (show y≤155 by omega)
    omega
  obtain ⟨hp₁,hp₂⟩ := prime_option hp hr hp₀ hr₀ hy' he (by rw [hw.qy];decide)
  obtain ⟨hq₁,hq₂⟩ := prime_option hq hr hq₀ hr₀ hx' he (by rw [hw.qx];decide)
  obtain ⟨hr₁,hr₂⟩ := prime_option hr hp hr₀ hp₀ (by rwa [mul_comm r p]) he
    (by rw [mul_comm r p,hw.qy];decide)
  have h₀ := hh _ _ hx hq₂ hr₂
  have h₁ := hh _ _ hy hp₂ hr₂
  have h₂ := hh _ _ hv hp₂ hq₂
  refine ⟨hp₁,hq₁,hr₁,by omega,?_⟩
  by_cases hi : 8≤r
  · rcases h₂ with hh|hh
    · have ht := binary_prime_pair hf hp hr (by omega) hi hy' he (by rw [hw.qy];decide)
      rw [hw.qy] at ht
      omega
    have ht := binary_prime_pair hf hq hr (by omega) hi hx' he (by rw [hw.qx];decide)
    rw [hw.qx] at ht
    omega
  have ht := binary_prime_pair hf hp hq (by omega) (by omega) hv' he hw.qv.le
  omega

end A211384Dual18
#print axioms A211384Dual18.Triple.binary
