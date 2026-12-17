import A211384Super

/-!
# Small jumps at a prime times a fixed odd prime power

For each B, large x cannot have a(x) ≥ a(x−1) + a(x)/B when
x = m q, q is prime and m is a fixed power of an odd prime.
This applies in particular to a jump immediately before a unit step.
The stronger bound uses no information at x+1.
-/

namespace SuperGrowth.Triple.Offset
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter SuperGrowth
set_option maxHeartbeats 3000000

variable {p q x y m k b : ℕ}

private theorem capped (hx : 3≤x) :
    a x ≤ a (x-1)+x.properDivisors.lcm a := by
  rw [recurrence x hx,add_mul,one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _

private theorem power_row (hp : p.Prime) (hq : q.Prime) (k : ℕ) :
    (p^(k+1)*q).properDivisors.lcm a ∣ a (p^(k+1))*a (p^k*q) := by
  apply Finset.lcm_dvd
  intro y hy
  obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp hy
  obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hd
  rcases (Nat.dvd_prime hq).mp hv with rfl|rfl
  · rw [mul_one];exact dvd_mul_of_dvd_left (term_dvd hu) _
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp hu
  have hi' : i≤k := by
    by_contra! he
    rw [show i=k+1 by omega] at hl
    omega
  exact dvd_mul_of_dvd_right (term_dvd
    (Nat.mul_dvd_mul (pow_dvd_pow p hi') dvd_rfl)) _

theorem slight (B C : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ m : ℕ, 3*m ≤ x →
      x.properDivisors.lcm a ≤ C*a m →
      B*(a x-a (x-1)) < a (x-1) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (above_two (B*C) 5 2 (by decide) (by decide))
  filter_upwards [eventually_ge_atTop (3*N+6)] with x hx m hm hc
  have h₁ : N ≤ max m N := le_max_right _ _
  have h₂ : 5*max m N ≤ 2*(x-1) := by omega
  have h₃ := capped (show 3≤x by omega)
  have h₄ := Nat.mul_le_mul_left B (show a x-a (x-1)≤C*a m by omega)
  rw [←mul_assoc] at h₄
  exact h₄.trans_lt ((Nat.mul_le_mul_left (B*C) (increasing.monotone (le_max_left m N))).trans_lt
    (hN _ h₁ _ h₂))

theorem bounded_power (B D : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ p q k : ℕ, p.Prime → q.Prime → 3≤p →
      x=p^(k+1)*q → p^(k+1)≤D → B*(a x-a (x-1)) < a (x-1) := by
  filter_upwards [slight B (a D)] with x hx p q k hp hq hp₀ he hd
  apply hx (p^k*q)
  · rw [he,pow_succ',mul_assoc];exact Nat.mul_le_mul_right _ hp₀
  rw [he]
  refine (Nat.le_of_dvd ?_ (power_row hp hq k)).trans
    (Nat.mul_le_mul_right _ (increasing.monotone hd))
  exact Nat.mul_pos ((pow_pos hp.pos _).trans_le (increasing.id_le _))
    ((Nat.mul_pos (pow_pos hp.pos _) hq.pos).trans_le (increasing.id_le _))

theorem smooth_predecessor (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p q k : ℕ, p.Prime → q.Prime → 3≤p →
      n-1=p^(k+1)*q → p^(k+1)≤D → a n=a (n-1)+1 →
      4*a n < 5*a (n-2)+4 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (bounded_power 4 D)
  filter_upwards [eventually_ge_atTop (N+2)] with n hn p q k hp hq hp₀ he hd hu
  have := hN (n-1) (by omega) p q k hp hq hp₀ he hd
  rw [show n-1-1=n-2 by omega] at this
  omega

end SuperGrowth.Triple.Offset
#print axioms SuperGrowth.Triple.Offset.slight
#print axioms SuperGrowth.Triple.Offset.bounded_power
#print axioms SuperGrowth.Triple.Offset.smooth_predecessor
