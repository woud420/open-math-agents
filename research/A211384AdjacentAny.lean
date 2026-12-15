import A211384AdjacentGap

/-!
# Consecutive term quotients force consecutive index quotients for arbitrary divisors
-/
namespace A211384Adjacent
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

/-- Two consecutive multiples of half the width, rounded up. -/
theorem two_multiples {n p q l k : ℕ} (hp : 0<p) (hpq : p<q)
    (hn : n=k*p) (hn' : n-1=l*q) (hk : l+2≤k) :
    ∃ m u, p≤m*u ∧ (m+1)*u≤q ∧ m*((m+1)*u)<n := by
  let u := (q-p+1)/2
  have hu : 0<u := by unfold u;omega
  have h₀ := Nat.mul_le_mul_right p hk
  rw [add_mul,←hn] at h₀
  have h₁ : l*q≤l*(p+2*u) := Nat.mul_le_mul_left _ (by unfold u;omega)
  rw [mul_add,mul_left_comm l 2,←hn'] at h₁
  have h₂ : p≤l*u := by omega
  let m := (p-1)/u+1
  have hm : m≤l := (Nat.div_lt_iff_lt_mul hu).mpr (by omega)
  have h₃ := Nat.lt_div_mul_add (a:=p-1) hu
  have h₄ := Nat.div_mul_le_self (p-1) u
  have h₅ : p≤m*u ∧ (m+1)*u≤q := by
    unfold m
    simp only [add_mul,one_mul]
    have : 2*u≤q-p+1 := by unfold u;omega
    omega
  refine ⟨m,u,h₅.1,h₅.2,?_⟩
  have := Nat.mul_le_mul hm h₅.2
  omega

theorem any_alignment {n p q k l U V : ℕ} (hp : 2≤p) (hpq : p<q)
    (hu : Bad n) (hn : n=k*p) (hn' : n-1=l*q)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V) (hc : U=V+1) :
    k=l+1 := by
  have h₀ : l<k := by
    by_contra! h
    have := Nat.mul_le_mul h hpq.le
    have := hu.1
    omega
  by_contra! h
  obtain ⟨m,u,hm,hj,hl⟩ := two_multiples (by omega) hpq hn hn' (by omega)
  have h₁ := multiple_gap (d:=1) (by omega) hpq hu ha hb hm hj (by simpa using hl)
  omega

/-- No pair of indices in the closed interval has a common multiple
below n. This applies even to the two endpoints themselves. -/
theorem lcm_bound {n p q U V : ℕ} (hp : 0<p) (hpq : p<q) (hu : Bad n)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V) (hc : U=V+1)
    {x y : ℕ} (hx : p≤x) (hy : x<y) (hy' : y≤q) :
    n≤x.lcm y := by
  by_contra! h
  have h₀ : 0<x := hp.trans_le hx
  have h₁ := unit_width hy (Nat.lcm_pos h₀ (h₀.trans hy)) h
    (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_right ..)
  have h₂ := quotient_gap (d:=1) hp hpq hu ha hb (widen (pos _ h₀) (pos _ (h₀.trans hy))
    (increasing.monotone hx) (increasing.monotone hy') (by simpa using h₁))
  omega

#print axioms any_alignment
#print axioms lcm_bound
end A211384Adjacent
