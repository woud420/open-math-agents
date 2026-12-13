import A211384SquareInterval

/-!
# Joint multiplicities at a prime-square unit step

Write X=a(p), Y=a(p−1)=X−1, A=a(p²), B=a(p²−1). For every
k with X^k dividing A there is a unique nonnegative integer c
with A=X^k(1+cY). The pair k,c determines gcd(B/Y,Y) exactly.
There is no assumption on the prime factors of A or B.
-/

namespace A211384ResidueJoint
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1200000

private theorem expand (Y k : ℕ) :
    ∃ t : ℕ, (Y+1)^k = 1+Y*(k+Y*t) := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨k+t+Y*t,?_⟩
    rw [pow_succ,ht]
    ring

theorem joint {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (hk : (a p)^k ∣ a (p^2)) :
    let Y := a (p-1)
    let B := a (p^2-1)
    ∃ c : ℕ, a (p^2) = (a p)^k*(1+Y*c) ∧
      B/Y ≡ k+c [MOD Y] ∧ (B/Y).gcd Y = (k+c).gcd Y ∧
      ∀ d, d ∣ Y → (Y*d ∣ B ↔ d ∣ k+c) := by
  let Y := a (p-1)
  let B := a (p^2-1)
  have hy : 0 < Y := positive _ (by omega)
  have hb : Y ∣ B := term_dvd (by simpa using Nat.sub_dvd_pow_sub_pow p 1 2)
  have hx : a p = Y+1 := OMA.A211384.prime_increment p hp3 hp
  obtain ⟨u,hu'⟩ := hk
  have hu0 : 0 < u := Nat.pos_of_mul_pos_left
    (hu' ▸ (positive _ (pow_pos hp.pos 2)) : 0 < (a p)^k*u)
  obtain ⟨t,ht⟩ := expand Y k
  rw [← hx] at ht
  have hB : B+1 = (1+Y*(k+Y*t))*u := by rw [← ht,← hu',hu]
  have hd : Y ∣ u-1 := by
    rw [add_mul,one_mul,mul_assoc] at hB
    have h₁ : Y ∣ B - Y*((k+Y*t)*u) := Nat.dvd_sub hb (dvd_mul_right ..)
    rwa [show B-Y*((k+Y*t)*u) = u-1 by omega] at h₁
  obtain ⟨c,hc⟩ := hd
  have hcu : u = 1+Y*c := by omega
  have hex : B = Y*(k+c+Y*(t+c*(k+Y*t))) := by
    apply Nat.add_right_cancel (m:=1)
    rw [hB,hcu]
    ring
  have hdiv : B/Y = k+c+Y*(t+c*(k+Y*t)) := by rw [hex,Nat.mul_div_cancel_left _ hy]
  have hm : B/Y ≡ k+c [MOD Y] := by
    rw [hdiv,add_comm]
    exact Nat.ModEq.modulus_mul_add
  refine ⟨c,by rw [hu',hcu],hm,hm.gcd_eq,?_⟩
  intro d hdy
  have hd' : Y*d ∣ Y*(B/Y) ↔ d ∣ k+c := by
    rw [Nat.mul_dvd_mul_iff_left hy]
    exact hm.dvd_iff hdy
  rwa [Nat.mul_div_cancel' hb] at hd'

theorem growth {p k d : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (hk : (a p)^k ∣ a (p^2))
    (hpos : 0 < k) (hd : d ∣ a (p-1)) (hdb : a (p-1)*d ∣ a (p^2-1)) :
    (a p)^k * (1+a (p-1)*(d-k)) ≤ a (p^2) := by
  obtain ⟨c,he,_,_,hm⟩ := joint hp hp3 hu hk
  have hc := Nat.le_of_dvd (show 0 < k+c by omega) ((hm d hd).mp hdb)
  rw [he]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

theorem gap {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (hk : (a p)^k ∣ a (p^2)) :
    a (p^2) = (a p)^k ∨ (a p)^(k+1) ≤ a (p^2) := by
  obtain ⟨c,he,_⟩ := joint hp hp3 hu hk
  rcases Nat.eq_zero_or_pos c with h|h
  · left; simpa [h] using he
  right
  have hx := OMA.A211384.prime_increment p hp3 hp
  rw [he,pow_succ]
  apply Nat.mul_le_mul_left
  have := Nat.le_mul_of_pos_right (a (p-1)) h
  omega

end A211384ResidueJoint
