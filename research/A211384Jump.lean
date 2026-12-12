import A211384Layers
import A211384Orders

/-!
# The last two steps before p = 2b+1

Compare the two integer multipliers at 2b and 2b−2. When b is prime
their denominators are consecutive. The intervening step must both
fit the rounding interval at 2b and reach a multiple of a(3).
-/

namespace A211384Jump
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384Research
open A211384Prefix (increasing)

private theorem modulus_le {b : ℕ} (hb : b.Prime) :
    modulus (2*b) ≤ 3*a b := by
  apply Nat.le_of_dvd (Nat.mul_pos (by decide) (positive b hb.pos))
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨⟨m,hm⟩,hlt⟩ := Nat.mem_properDivisors.mp hd
  have hdm : b ∣ d*m := hm ▸ dvd_mul_left ..
  rcases hb.dvd_mul.mp hdm with h | h
  · obtain ⟨r,rfl⟩ := h
    have hr : r*m = 2 := by
      apply Nat.eq_of_mul_eq_mul_left hb.pos
      rw [← mul_assoc,← hm,Nat.mul_comm]
    rcases (Nat.dvd_prime Nat.prime_two).mp (show r ∣ 2 from ⟨m,hr.symm⟩) with h|h
    · rw [h,mul_one]
      exact dvd_mul_left ..
    rw [h,mul_comm b 2] at hlt
    exact (lt_irrefl _ hlt).elim
  · obtain ⟨r,rfl⟩ := h
    have hr : d*r = 2 := by
      apply Nat.eq_of_mul_eq_mul_left hb.pos
      rw [mul_left_comm,← hm,Nat.mul_comm]
    have h2 := term_dvd (show d ∣ 2 from ⟨r,hr.symm⟩)
    rw [show a 2 = 3 by decide] at h2
    exact h2.trans (dvd_mul_right ..)

def jump (b : ℕ) := a (2*b-1)-a (2*(b-1))

theorem window {b k l : ℕ} (hb : b.Prime) (hb3 : 3 ≤ b)
    (hk : a (2*b) = k*a b) (hl : a (2*(b-1)) = l*a (b-1)) :
    2 ≤ l ∧ jump b ≤ modulus (2*b-1) ∧
    jump b + l*a b < k*a b + l ∧ k*a b + l ≤ jump b + l*a b + 3*a b ∧
    (k ≤ a (b-1) → l ≤ k ∧ jump b < (k-l)*a b+l ∧
      (k-l)*a b + l ≤ jump b + 3*a b) := by
  have hu := OMA.A211384.prime_increment b hb3 hb
  have h1 := increasing (show b-1 < 2*(b-1) by omega)
  have h2 := increasing (show 2*(b-1) < 2*b-1 by omega)
  have h3 := increasing (show 2*b-1 < 2*b by omega)
  have h4 := step_bound (2*b-1) (by omega)
  rw [show 2*b-1-1 = 2*(b-1) by omega] at h4
  have h5 := (step_bound (2*b) (by omega)).trans
    (Nat.add_le_add_left (modulus_le hb) _)
  have ht : 2 ≤ l := by
    by_contra! h
    have := Nat.mul_le_mul_right (a (b-1)) (show l ≤ 1 by omega)
    rw [one_mul] at this
    omega
  have hd : l*a b = l*a (b-1)+l := by rw [hu,mul_add,mul_one]
  have hs : jump b+l*a b < k*a b+l ∧ k*a b+l ≤ jump b+l*a b+3*a b := by
    unfold jump
    omega
  refine ⟨ht, by unfold jump; omega, hs.1, hs.2, ?_⟩
  intro hsmall
  have hle : l ≤ k := by
    by_contra! h
    have h' := Nat.mul_le_mul_right (a (b-1)) (show k+1 ≤ l by omega)
    rw [add_mul,one_mul,← hl] at h'
    rw [hu,mul_add,mul_one] at hk
    omega
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right (a b) hle
  omega

/-- A power of two common to the two factors at 2b−2 forces a
quantitative jump at 2b−1, unless the final multiplier is large. -/
theorem large_step {p b j k l h : ℕ} (hp : p.Prime) (hb : b.Prime) (hb3 : 3 ≤ b)
    (he : p = 2*b+1) (hj : a p = 4^j) (hk : a (2*b) = k*a b)
    (hl : a (2*(b-1)) = l*a (b-1)) (hd : 2^h ∣ a (b-1)) (hd' : 2^h ∣ l)
    (hsmall : k ≤ a (b-1)) :
    2^h ≤ k-l+1 ∧ (2^h-1)*a b+l ≤ jump b+3*a b ∧
    (2^h-1)*a b+l ≤ modulus (2*b-1)+3*a b := by
  have hlt := increasing (show b-1 < p by omega)
  have hs := Nat.le_of_dvd (positive (b-1) (by omega)) hd
  have hex := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (show (2:ℕ)^h < 2^(2*j) by rw [pow_mul,show (2:ℕ)^2=4 by decide]; omega)
  have hdvd := Nat.pow_dvd_pow 2 hex.le
  rw [pow_mul,show (2:ℕ)^2=4 by decide,← hj,OMA.A211384.prime_increment p (by omega) hp,
    show p-1 = 2*b by omega, hk, OMA.A211384.prime_increment b hb3 hb, mul_add, mul_one,
    add_assoc] at hdvd
  have hd1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hd k)).mp hdvd
  obtain ⟨_,hM,_,_,hw⟩ := window hb hb3 hk hl
  obtain ⟨hle,_,hu⟩ := hw hsmall
  have hd2 := Nat.dvd_sub hd1 hd'
  rw [show k+1-l = k-l+1 by omega] at hd2
  have hle' := Nat.le_of_dvd (Nat.succ_pos _) hd2
  have hmul := Nat.mul_le_mul_right (a b) (show 2^h-1 ≤ k-l by omega)
  exact ⟨hle',by omega,by omega⟩

/-- The doubling multiplier is forced throughout the last third of the
value range. Every term there must be a multiple of three. -/
theorem flat {n q : ℕ} (h : a (2*n) = 2*a n) (hq : 0 < q)
    (hlt : q < n) (hclose : 2*a n ≤ 3*a q) :
    a (2*q) = 2*a q ∧ 3 ∣ a q := by
  obtain ⟨l,hl⟩ := term_dvd (dvd_mul_left q 2)
  rw [mul_comm _ l] at hl
  have h1 := increasing (show 2*q < 2*n by omega)
  have h2 := increasing (show q < 2*q by omega)
  have h3 : 3 ∣ a (2*q) := (show 3 ∣ a 2 by decide).trans (term_dvd (dvd_mul_right ..))
  have hl2 : l = 2 := by
    by_contra he
    rcases le_or_gt l 1 with hu|hu
    · have hh := Nat.mul_le_mul_right (a q) hu
      rw [one_mul] at hh
      omega
    have := Nat.mul_le_mul_right (a q) (show 3 ≤ l by omega)
    omega
  subst l
  exact ⟨hl, by omega⟩

/-- No odd prime index can lie in this part of the range. -/
theorem last_third {n q : ℕ} (h : a (2*n) = 2*a n) (hq : q.Prime) (h3 : 3 ≤ q)
    (hlt : q < n) : 3*a q < 2*a n := by
  have hu := OMA.A211384.prime_increment q h3 hq
  have h2 : 2 ∣ q-1 := by obtain ⟨s,hs⟩ := hq.odd_of_ne_two (by omega); omega
  have hprev := (show 3 ∣ a 2 by decide).trans (term_dvd h2)
  by_contra! hc
  have hdiv := (flat h hq.pos hlt hc).2
  omega

theorem three {p b j : ℕ} (hp : p.Prime) (hb : b.Prime) (hb3 : 3 ≤ b)
    (he : p = 2*b+1) (hj : a p = 4^j) (hk : a (2*b) = 3*a b) :
    a (2*(b-1)) = 2*a (b-1) ∧ 4 ∣ jump b ∧ jump b ≤ a (b-1) ∧
    ∀ q : ℕ, q.Prime → 3 ≤ q → q < b-1 → 3*a q < 2*a (b-1) := by
  have hpp := OMA.A211384.prime_increment p (by omega) hp
  rw [show p-1 = 2*b by omega] at hpp
  have hu := OMA.A211384.prime_increment b hb3 hb
  obtain ⟨h515,hr,_⟩ := candidate hp (by omega) he hj
  have hj2 : 2 ≤ j := (show 2 ≤ 230 by decide).trans (A211384Floor.exponent hp hr hj)
  have h16 : 16 ∣ 4^j := Nat.pow_dvd_pow 4 hj2
  have h4 : 4 ∣ a (b-1) := by omega
  have hv := (show 4 ∣ a 3 by decide).trans (term_dvd (show 3 ∣ 2*b-1 by omega))
  have hlt := increasing (show 2*b-1 < 2*b by omega)
  have hl' := increasing (show 2*(b-1) < 2*b-1 by omega)
  obtain ⟨l,hl⟩ := term_dvd (dvd_mul_left (b-1) 2)
  rw [mul_comm _ l] at hl
  have hle := (window hb hb3 hk hl).1
  have heq : l = 2 := by
    by_contra hne
    have := Nat.mul_le_mul_right (a (b-1)) (show 3 ≤ l by omega)
    omega
  subst l
  refine ⟨hl, ?_, ?_, fun _ hq hq3 hq' => last_third hl hq hq3 hq'⟩
  all_goals unfold jump; omega

/-- To reach this exceptional multiplier, at least a third of the value
at b−1 must have accumulated after every earlier nonmultiple of three.
All the rounding moduli in this test use terms at indices ≤ (b−1)/2. -/
theorem earlier_cost {p b j q t : ℕ} (hp : p.Prime) (hb : b.Prime) (hb3 : 3 ≤ b)
    (he : p = 2*b+1) (hj : a p = 4^j) (hk : a (2*b) = 3*a b)
    (hq : 2 ≤ q) (ht : q+t = b-1) (ht0 : 0 < t) (h3 : ¬ 3 ∣ a q) :
    a q < 2*∑ i ∈ Finset.range t, modulus (q+i+1) := by
  have h := (three hp hb hb3 he hj hk).1
  have hl : 3*a q < 2*a (b-1) := by
    by_contra! hc
    exact h3 (flat h (by omega) (by omega) hc).2
  have hu := envelope_bound q t hq
  rw [ht, envelope] at hu
  omega

/-- In the prime-exponent case an earlier nonmultiple of three close to
a(b−1) rules out the only small cofactor. -/
theorem costly {p b j k q t : ℕ} (hp : p.Prime) (hb : b.Prime) (hb3 : 3 ≤ b)
    (he : p = 2*b+1) (hj : a p = 4^j) (hk : a (2*b) = k*a b) (hj' : j.Prime)
    (hq : 2 ≤ q) (ht : q+t = b-1) (ht0 : 0 < t) (h3 : ¬ 3 ∣ a q)
    (hc : 2*∑ i ∈ Finset.range t, modulus (q+i+1) ≤ a q) :
    6*j+3 ≤ k ∧ (6*j+3)*a b ≤ envelope b b := by
  have hr := (candidate hp (by omega) he hj).2.1
  have hj5 := A211384Floor.exponent hp hr hj
  have hk' : a (p-1) = k*a b := by rwa [show p-1 = 2*b by omega]
  have hne : k ≠ 3 := by
    rintro rfl
    exact hc.not_gt (earlier_cost hp hb hb3 he hj hk hq ht ht0 h3)
  have hle := (A211384Layers.prime_cofactor hp hb hb3 he hj hk' hj' (by omega)).2.2.resolve_left hne
  have hem := envelope_bound b b (by omega)
  rw [show b+b=2*b by omega,hk] at hem
  exact ⟨hle,(Nat.mul_le_mul_right _ hle).trans hem⟩

end A211384Jump
