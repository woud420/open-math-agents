import A211384SuperTripleDualBands

/-!
# Separation and forced prime-scale decreases for low cofactor quotients

Bounded doubling quotients on both p*d and q*d force either q>2p
or relative closeness of the primes. In the first branch,
arbitrarily large growth is forced between the two intervals.
In the second branch, the gap contains only a bounded number of
prime hits with a prescribed common divisor in the doubled row.
-/
namespace SuperGrowth.Triple.Dual
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q d k i x y n K B C : ℕ}

theorem near (hK : 0 < K) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p q d : ℕ, n=p*q*d → 0<p → p≤q → q≤2*p →
      Q 2 (p*d) ≤ C → Q 2 (q*d) ≤ C → K*(q-p) < p := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (cluster C K hK)
  filter_upwards [eventually_gt_atTop (2*(T*T))] with n hn p q d he hp ho hu hx hy
  subst n
  have hd := Nat.pos_of_mul_pos_left (show 0<p*q*d by omega)
  have ht : T ≤ p*d := by
    by_contra! hh
    have hp' := (Nat.le_mul_of_pos_right _ hd).trans hh.le
    have h₀ := Nat.mul_le_mul hh.le (show q ≤ 2*T by omega)
    rw [mul_right_comm p d, mul_left_comm T] at h₀
    omega
  have hh := hT _ ht (q*d) (Nat.mul_le_mul_right _ ho)
    (by rw [←mul_assoc];exact Nat.mul_le_mul_right _ hu)
    (by rw [←mul_Q];exact Nat.mul_le_mul_right _ hx)
    (by rw [←mul_Q];exact Nat.mul_le_mul_right _ hy)
  rw [←Nat.sub_mul,←mul_assoc] at hh
  exact Nat.lt_of_mul_lt_mul_right hh

theorem far (C B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p q d : ℕ, n=p*q*d → 0<p → 2*p<q →
      Q 2 (p*d) ≤ C → Q 2 (q*d) ≤ C → B*a (2*(p*d)) < a (q*d) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (above_two (C*B*C) 4 1 (by decide) (by decide))
  filter_upwards [eventually_gt_atTop (T*(B*a (2*T)))] with n hn p q d he hp ho hx hy
  subst n
  have hd := Nat.pos_of_mul_pos_left (show 0<p*q*d by omega)
  by_cases ht : T ≤ p*d
  · have hf : 4*(p*d) ≤ 1*(2*(q*d)) := by
      rw [one_mul,←mul_assoc,←mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have hh := hT _ ht _ hf
    by_contra! h
    apply hh.not_ge
    rw [mul_assoc,mul_assoc]
    calc
      _ ≤ C*a (q*d) := by rw [←mul_Q];exact Nat.mul_le_mul_right _ hy
      _ ≤ C*(B*a (2*(p*d))) := Nat.mul_le_mul_left _ h
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by
        rw [←mul_Q];exact Nat.mul_le_mul_right _ hx))
  have hm := (Nat.le_mul_of_pos_right p hd).trans (Nat.le_of_not_ge ht)
  have hq : B*a (2*T) < q*d := by
    by_contra! hh
    rw [mul_assoc] at hn
    exact hn.not_ge (Nat.mul_le_mul hm hh)
  exact (Nat.mul_le_mul_left B (increasing.monotone (by omega : 2*(p*d) ≤ 2*T))).trans_lt
    (hq.trans_le (increasing.id_le _))

end SuperGrowth.Triple.Dual
#print axioms SuperGrowth.Triple.Dual.near
#print axioms SuperGrowth.Triple.Dual.far
