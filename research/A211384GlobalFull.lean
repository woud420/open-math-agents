import A211384GlobalLink

/-!
# A power bound for every forward pair at any bad index

No primality or minimality hypothesis is needed. For d=k−l,
if d≥3^(r+1), then U−V>4^r.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Adjacent
set_option maxHeartbeats 2500000

theorem power_gap {p q k l n U V r : ℕ} (hp : 0<p) (hpq : p<q) (hu : Bad n)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V)
    (hn : n=k*p) (hn' : n-1=l*q) (hr : 3^(r+1)≤k-l) :
    V+4^r<U := by
  by_cases h : q<2*p
  · exact half_link hp hpq hu ha hb hn hn' h (power_scale r)
      (by rwa [pow_succ'] at hr)
  have h₀ : 2*a p≤a q := by
    have h₁ := Nat.mul_le_mul_right (a p) (mult_lower hp 2)
    rw [←mult_eq] at h₁
    exact h₁.trans (increasing.monotone (le_of_not_gt h))
  have h₁ := hu.2.2.2.2
  have h₂ : 2*V<U := by
    apply Nat.lt_of_mul_lt_mul_left (a:=a p)
    rw [←mul_assoc,mul_comm (a p)]
    exact (Nat.mul_le_mul_right V h₀).trans_lt (by omega)
  have h₃ : 4^(r+1)≤U := by
    apply Nat.le_of_mul_le_mul_right _ (pos p hp)
    rw [mul_comm U,←ha,hn]
    exact (power_scale (r+1) p hp).trans
      (increasing.monotone (Nat.mul_le_mul_right _ (by omega)))
  rw [pow_succ'] at h₃
  omega

theorem power_bound {p q k l n U V : ℕ} (hp : 0<p) (hpq : p<q) (hu : Bad n)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V)
    (hn : n=k*p) (hn' : n-1=l*q)
    {i j : ℕ} (hi : 0< i) (hij : 3^i≤4^j) :
    (k-l)^i<9^i*(U-V)^j := by
  by_cases h : k-l<3
  · have h₀ : V<U := quotient_gap (d:=0) hp hpq hu ha hb (by simp)
    exact (Nat.pow_lt_pow_left (by omega : k-l<9) hi.ne').trans_le
      (Nat.le_mul_of_pos_right _ (pow_pos (Nat.sub_pos_of_lt h₀) _))
  let r := Nat.log 3 (k-l)-1
  have h₀ : 1≤Nat.log 3 (k-l) := (Nat.le_log_iff_pow_le (by decide : 1<3)
    (by omega : k-l≠0)).mpr (by omega)
  have h₁ : r+1=Nat.log 3 (k-l) := by unfold r;omega
  have h₂ := power_gap hp hpq hu ha hb hn hn' (r:=r)
    (by rw [h₁];exact Nat.pow_log_le_self _ (by omega))
  have h₃ : k-l<9*3^r := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1<3) (k-l)
    rw [←h₁,pow_succ',pow_succ',←mul_assoc] at h
    exact h
  apply (Nat.pow_lt_pow_left h₃ hi.ne').trans_le
  rw [mul_pow,←pow_mul,mul_comm r,pow_mul]
  apply Nat.mul_le_mul_left
  apply (Nat.pow_le_pow_left hij r).trans
  rw [←pow_mul,mul_comm j,pow_mul]
  exact Nat.pow_le_pow_left (by omega) _

theorem universal {p q k l n U V : ℕ} (hp : 0<p) (hpq : p<q) (hu : Bad n)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V) (hn : n=k*p) (hn' : n-1=l*q) :
    (k-l)^82<9^82*(U-V)^65 :=
  power_bound hp hpq hu ha hb hn hn' (by decide) (by decide)

theorem linear {p q k l n U V : ℕ} (hp : 0<p) (hpq : p<q) (hu : Bad n)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V)
    (hn : n=k*p) (hn' : n-1=l*q) (hd : 729≤k-l) :
    V+(k-l)<U := by
  have h₀ := scale_large (show 243≤(k-l)/3 by omega)
  by_cases h : q<2*p
  · have := half_link hp hpq hu ha hb hn hn' h h₀ (by omega)
    omega
  have h₁ : 2*a p≤a q := by
    have h₁ := Nat.mul_le_mul_right (a p) (mult_lower hp 2)
    rw [←mult_eq] at h₁
    exact h₁.trans (increasing.monotone (le_of_not_gt h))
  have h₂ := hu.2.2.2.2
  have h₃ : 2*V<U := by
    apply Nat.lt_of_mul_lt_mul_left (a:=a p)
    rw [←mul_assoc,mul_comm (a p)]
    exact (Nat.mul_le_mul_right V h₁).trans_lt (by omega)
  have h₄ : 3*k+2≤U := by
    apply Nat.le_of_mul_le_mul_right _ (pos p hp)
    rw [mul_comm U,←ha,hn]
    exact scale_large (by omega) p hp
  omega

#print axioms power_gap
#print axioms universal
#print axioms linear
end A211384Global
