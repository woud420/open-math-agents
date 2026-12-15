import A211384AdjacentPack
import A211384AdjacentAlign

/-!
# Quantitative obstruction for arbitrary divisors

At a unit step, divide a(n) by a(p) and a(n−1) by a(q), where p<q.
Every chain of consecutive positive multiples in [p,q] contributes
one per link to the lower bound on the gap of these quotients, provided
the common multiple for its last link remains below n.
-/
namespace A211384Adjacent
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 1800000

theorem multiple_gap {p q n U V m u d : ℕ} (hp : 0<p) (hpq : p<q)
    (hu : Bad n) (ha : a n=a p*U) (hb : a (n-1)=a q*V)
    (hm : p≤m*u) (hj : (m+d)*u≤q) (hl : (m+d-1)*((m+d)*u)<n) :
    V+d<U := by
  have h₀ := hp.trans_le hm
  have h₁ := Nat.pos_of_mul_pos_right h₀
  have h₂ := Nat.pos_of_mul_pos_left h₀
  apply quotient_gap hp hpq hu ha hb
  exact widen (pos _ h₀) (pos _ (by positivity)) (increasing.monotone hm)
    (increasing.monotone hj) (chain h₁ h₂ d hl)

theorem small_gap {p q n U V : ℕ} (hp : 0<p) (hpq : p<q)
    (hu : Bad n) (ha : a n=a p*U) (hb : a (n-1)=a q*V)
    (hl : (q-1)*q<n) : V+(q-p)<U := by
  exact multiple_gap (m:=p) (u:=1) hp hpq hu ha hb (by omega) (by omega)
    (by rwa [Nat.add_sub_of_le hpq.le,mul_one])

theorem gap {p q n U V l u : ℕ} (hp : 0<p) (hpq : p<q)
    (hu : Bad n) (ha : a n=a p*U) (hb : a (n-1)=a q*V)
    (hn : n-1=l*q) (hu' : 0<u) :
    V+(min (q/u) (l+1)-((p-1)/u+1))<U := by
  let m := (p-1)/u+1
  let j := min (q/u) (l+1)
  by_cases h : m≤j
  · have h₀ : p≤m*u := by
      have := Nat.lt_div_mul_add (a:=p-1) hu'
      unfold m
      rw [add_mul,one_mul]
      omega
    have h₁ : (m+(j-m))*u≤q := by
      rw [Nat.add_sub_of_le h]
      exact (Nat.le_div_iff_mul_le hu').mp (min_le_left ..)
    have h₂ : m+(j-m)-1≤l := by
      rw [Nat.add_sub_of_le h]
      have : j≤l+1 := min_le_right ..
      omega
    have h₃ := Nat.mul_le_mul h₂ h₁
    rw [←hn] at h₃
    exact multiple_gap hp hpq hu ha hb h₀ h₁ (h₃.trans_lt (by have := hu.1;omega))
  change V+(j-m)<U
  rw [Nat.sub_eq_zero_of_le (by omega)]
  exact quotient_gap hp hpq hu ha hb (by simp)

#print axioms multiple_gap
#print axioms small_gap
#print axioms gap
end A211384Adjacent
