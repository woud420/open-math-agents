import A211384ScaleFirst
import A211384ProngClimb

/-!
# Products of a prime power and an odd prime

For k=r^(j+1) and a common divisor d of k−1 and p−1 with d≥r^j,
the greedy bound at k is at most a(d). Therefore any bad kp with
a(k)≤a(kp)/a(p)≤a(k)+a(d)−M(k) gives a unit step at k. The case
of equality with a(k) needs no bound on the growth of a.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

variable {k p d r j : ℕ}

theorem near_product (hu : Bad (k*p)) (hk : 3≤k) (hp : 3≤p) (hp' : p.Prime)
    (hd : d∣k-1) (he : d∣p-1)
    (hs : a k ≤ mult k p) (ht : mult k p + M k ≤ a k + a d) :
    mult k p = a k ∧ a k=a (k-1)+1 := by
  have h₀ : d∣k*p-1 := by
    have := Nat.le_mul_of_pos_left p (show 0<k by omega)
    have h := dvd_add (dvd_mul_of_dvd_left hd p) he
    rw [Nat.sub_mul,one_mul] at h
    rwa [show k*p-1=k*p-p+(p-1) by omega]
  have h₁ := (Nat.modEq_zero_iff_dvd.mpr (term_dvd h₀)).add_right 1
  rw [←hu.2.2.2.2,zero_add,mult_eq] at h₁
  have h₂ := (Nat.modEq_zero_iff_dvd.mpr (term_dvd he)).add_right 1
  rw [←OMA.A211384.prime_increment _ hp hp',zero_add] at h₂
  have h₃ := h₂.mul_left (mult k p)
  rw [mul_one] at h₃
  have h₄ := (Nat.modEq_zero_iff_dvd.mpr (term_dvd hd)).add_right 1
  rw [zero_add] at h₄
  have h₅ := increasing (show k-1<k by omega)
  have h₆ := (Nat.modEq_iff_dvd' (show a (k-1)+1≤mult k p by omega)).mp
    (h₄.trans (h₁.symm.trans h₃))
  have := greedy k hk
  by_contra! h
  have h₇ := Nat.le_of_dvd (show 0<mult k p-(a (k-1)+1) by omega) h₆
  omega

theorem power_product (hu : Bad (k*p)) (hk : 26≤k) (hc : ¬k.Prime)
    (hp : 3≤p) (hp' : p.Prime) (hr : r.Prime) (h : k=r^(j+1))
    (hd : d∣k-1) (he : d∣p-1) (hsize : r^j≤d)
    (hs : a (k*p)=a k*a p) : Bad k ∧ Earlier (k*p) := by
  have h₀ : M k ≤ a d := by
    rw [h]
    exact (A211384Prong.power_modulus hr j).trans (increasing.monotone hsize)
  rw [mult_eq] at hs
  have h₁ := Nat.eq_of_mul_eq_mul_right (pos _ hp'.pos) hs
  have h₂ := near_product hu (by omega) hp hp' hd he h₁.ge (by omega)
  have h₃ : Bad k := ⟨by omega,hc,by omega,by omega,h₂.2⟩
  have h₄ : k<k*p := by
    simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1<p) (by omega : 0<k)
  exact ⟨h₃,k,h₄,h₃⟩

end A211384Global
#print axioms A211384Global.power_product
