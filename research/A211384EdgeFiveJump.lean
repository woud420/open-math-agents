import A211384EdgeSeven

/-!
# Five primes exclude all half quotients through thirteen

At a prime t congruent to eleven modulo sixteen the equality Q₃(t−1)=Q₃(t)
would force 4 to divide that quotient. Up to 19, each of these four values
is inconsistent with 72 dividing a(3t−1).

Each such prime therefore costs a strict increase. Five increases cost
at least (16/15)^5 or (19/18)^5 depending on the upper bound.
-/

namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 3500000

variable {m p q r s t : ℕ}

theorem edge_jump (hp : t.Prime) (hl : 21≤t) (hr : t%16=11)
    (hu : mult 3 t≤19) : mult 3 (t-1)< mult 3 t := by
  have h₀ := OMA.A211384.prime_increment t (by omega) hp
  have h₁ := increasing (show 3*(t-1)<3*t-1 by omega)
  have h₂ := increasing (show 3*t-1<3*t by omega)
  have h₃ := (show 4∣a 3 by decide).trans (term_dvd (dvd_mul_right 3 (t-1)))
  have h₄ := (show 4∣a 3 by decide).trans (term_dvd (dvd_mul_right 3 t))
  have h₅ := (show 72∣a 16 by decide +kernel).trans (term_dvd (show 16∣3*t-1 by omega))
  have h₆ := (show 3∣a 2 by decide).trans (term_dvd (show 2∣t-1 by omega))
  have h₇ : t-1≤a (t-1) := increasing.id_le _
  by_contra! h
  rcases lt_or_eq_of_le h with h|h
  · have hh := Nat.mul_le_mul_right (a (t-1)) (show mult 3 t+1≤ mult 3 (t-1) by omega)
    rw [add_mul,one_mul,←mult_eq] at hh
    rw [mult_eq 3 t,h₀,mul_add,mul_one] at h₂
    omega
  rw [mult_eq 3 t,h] at h₄ h₂
  rw [mult_eq 3 (t-1)] at h₁ h₃
  rw [h₀,mul_add,mul_one] at h₂ h₄
  have hh : 4∣mult 3 (t-1) := by omega
  have hi := Nat.mul_dvd_mul hh h₆
  have hj : mult 3 (t-1)=16 := by omega
  rw [hj] at h₁ h₂
  omega

theorem edge_cost {B : ℕ} (hp : t.Prime) (hl : 21≤t) (hr : t%16=11)
    (hu : mult 3 t≤B+1) (hb : B≤18) :
    B*a (3*t)>(B+1)*a (3*(t-1)) := by
  have h₀ := edge_jump hp hl hr (by omega)
  have h₁ : (B+1)*mult 3 (t-1)≤B*mult 3 t := by nlinarith
  have h₂ := Nat.mul_le_mul_right (a (t-1)) h₁
  have h₃ := OMA.A211384.prime_increment t (by omega) hp
  have h₄ : 0<B*mult 3 t := by nlinarith [mult_lower hp.pos 3]
  rw [mul_assoc,mul_assoc,←mult_eq] at h₂
  rw [mult_eq 3 t,h₃,mul_add,mul_one,mul_add]
  omega

theorem no_small_five (hm : 13≤ m) (ha : a (2*m)=2*a (2*m-1)+1)
    (hw : mult 2 (2*m-1)=3) (ht : mult 2 m≤13)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hu : t.Prime)
    (hl : m<p) (h₁ : p<q) (h₂ : q<r) (h₃ : r<s) (h₄ : s<t) (hb : 3*t≤4*m-2)
    (h₅ : p%16=11) (h₆ : q%16=11) (h₇ : r%16=11) (h₈ : s%16=11) (h₉ : t%16=11) :
    False := by
  obtain ⟨hV,hW,hX⟩ := triple_between hm ha hw
  have hY := (half_facts hm ha).2.2.1
  have hd : 5000000<2*m := lt_of_not_ge fun h => no_edge (by omega) h ha
  have hp₁ := increasing.monotone (show 3*m≤3*(p-1) by omega)
  have hq₁ := increasing.monotone (show 3*p≤3*(q-1) by omega)
  have hr₁ := increasing.monotone (show 3*q≤3*(r-1) by omega)
  have hs₁ := increasing.monotone (show 3*r≤3*(s-1) by omega)
  have ht₁ := increasing.monotone (show 3*s≤3*(t-1) by omega)
  have hl₁ := increasing.monotone hb
  rw [show 4*m-2=2*(2*m-1) by omega,mult_eq 2 (2*m-1),hw] at hl₁
  have high {B : ℕ} (h : 3*a (2*m)≤2*(B+1)*a m) (x : ℕ) (hl : m<x) (hh : x≤t) :
      mult 3 x≤B := by
    by_contra! h₀
    have h₁₀ := increasing hl
    have h₁₁ := increasing.monotone (Nat.mul_le_mul_left 3 hh)
    have h₁₃ := Nat.mul_le_mul (show B+1 ≤ mult 3 x by omega) (le_of_lt h₁₀)
    rw [←mult_eq] at h₁₃
    rw [mul_assoc] at h
    omega
  by_cases h : mult 2 m≤11
  · have h₀ : 3*a (2*m)≤2*(16+1)*a m := by
      rw [mult_eq 2 m,←mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have hp₂ := edge_cost (B:=15) hp (by omega) h₅ (high h₀ p hl (by omega)) (by decide)
    have hq₂ := edge_cost (B:=15) hq (by omega) h₆ (high h₀ q (by omega) (by omega)) (by decide)
    have hr₂ := edge_cost (B:=15) hr (by omega) h₇ (high h₀ r (by omega) (by omega)) (by decide)
    have hs₂ := edge_cost (B:=15) hs (by omega) h₈ (high h₀ s (by omega) (by omega)) (by decide)
    have ht₂ := edge_cost (B:=15) hu (by omega) h₉ (high h₀ t (by omega) le_rfl) (by decide)
    have h₁₀ : 12*a (2*m)≤11*a (3*m) := by
      rw [mult_eq 2 m,mult_eq 3 m,←mul_assoc,←mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  have h₀ : 3*a (2*m)≤2*(19+1)*a m := by
    rw [mult_eq 2 m,←mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hp₂ := edge_cost (B:=18) hp (by omega) h₅ (high h₀ p hl (by omega)) (by decide)
  have hq₂ := edge_cost (B:=18) hq (by omega) h₆ (high h₀ q (by omega) (by omega)) (by decide)
  have hr₂ := edge_cost (B:=18) hr (by omega) h₇ (high h₀ r (by omega) (by omega)) (by decide)
  have hs₂ := edge_cost (B:=18) hs (by omega) h₈ (high h₀ s (by omega) (by omega)) (by decide)
  have ht₂ := edge_cost (B:=18) hu (by omega) h₉ (high h₀ t (by omega) le_rfl) (by decide)
  have h₁₀ : 16*a (2*m)≤13*a (3*m) := by
    rw [mult_eq 2 m,mult_eq 3 m,←mul_assoc,←mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

#print axioms edge_jump
#print axioms edge_cost
#print axioms no_small_five
end A211384Edge
