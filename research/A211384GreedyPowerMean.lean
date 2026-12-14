import A211384GreedyMeans

/-!
# Strict descent by comparing a power with the next multiple of the preceding term
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem power_growth {d k t : ℕ} (hd : 26≤d) (hc : ¬d.Prime) (hk : 2≤k)
    (hu : Bad (d^k)) (hm : ¬Earlier (d^k)) (ht : 0<t)
    (h : t^k≤a (d-1)+1) : (a (d-1)+t)^k≤a (d^k) := by
  have h₀ : d-1∣d^k-1 := by simpa using Nat.pow_sub_one_dvd_pow_sub_one d (one_dvd k)
  have h₁ : a (d-1)+1≤offsets d 1 k := by
    by_contra! hn
    exact hm (chain_descent hd hc hk hu (by omega)).2
  have h₂ := mean_bound (by omega : 2≤d) (by decide : 0<1) hu h₀
    (show d^k*1∣d^k by simp) ht (h.trans h₁)
  rwa [show a 1=1 by decide,one_mul,mul_one] at h₂

theorem tail_offsets (d k : ℕ) :
    offsets d 1 (k+1)=(a d-a (d-1))*offsets d d k := by
  induction k with
  | zero => simp [offsets,first_extra]
  | succ k ih =>
    rw [offsets,ih,offsets,pow_succ,mul_one,mul_assoc]

theorem power_tail {d k t : ℕ} (hd : 26≤d) (hc : ¬d.Prime) (hk : 1≤k)
    (hu : Bad (d^(k+1))) (hm : ¬Earlier (d^(k+1))) (ht : 0<t)
    (h : (a d-a (d-1))*(t^k-1)≤a (d-1)) :
    a d*(a (d-1)+t)^k≤a (d^(k+1)) := by
  have h₀ : d-1∣d^(k+1)-1 := by simpa using Nat.pow_sub_one_dvd_pow_sub_one d (one_dvd (k+1))
  have h₁ : a (d-1)+1≤offsets d 1 (k+1) := by
    by_contra! hn
    exact hm (chain_descent hd hc (by omega) hu (by omega)).2
  rw [tail_offsets] at h₁
  have h₂ : t^k≤offsets d d k := by
    by_contra! hn
    have := Nat.mul_le_mul_left (a d-a (d-1)) (show offsets d d k≤t^k-1 by omega)
    omega
  have h₃ := mean_bound (by omega : 2≤d) (by omega : 0<d) hu h₀
    (show d^k*d∣d^(k+1) by rw [pow_succ]) ht h₂
  rwa [←pow_succ] at h₃

theorem power_descent {d k : ℕ} (hd : 26≤d) (hc : ¬d.Prime) (hk : 2≤k)
    (hu : Bad (d^k))
    (h : (a d-a (d-1))^k≤a (d-1)+1)
    (hs : a (d^k) < a d^k) : Earlier (d^k) := by
  by_contra hm
  have h₀ := increasing (show d-1<d by omega)
  have h₁ := power_growth hd hc hk hu hm (Nat.sub_pos_of_lt h₀) h
  rw [Nat.add_sub_of_le h₀.le] at h₁
  exact hs.not_ge h₁

#print axioms power_growth
#print axioms power_tail
#print axioms power_descent
end A211384Greedy
