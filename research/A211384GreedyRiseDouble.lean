import A211384GreedyRiseMargin

/-!
# At a short rise, the doubling interval must contain a large jump
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

variable {k d : ℕ}

theorem double_rise_gap (hk : 2≤k) (hd : 26≤d) (hc : ¬d.Prime)
    (hu : Bad (k*d)) (he : d-1∣k*d-1) (hm : ¬Earlier (k*d))
    (hv : mult 2 d=2) (hs : rise k d≤2) :
    a (2*(d-1))+a (d-1)<a (2*d) := by
  obtain ⟨z,hz,h⟩ := aligned_inverse hk hd hc hu he hm
  have h₀ := (rise_facts hk (show 1<d by omega)).1
  have h₁ := increasing (show d-1<d by omega)
  have h₂ := mult_eq 2 d
  rw [hv] at h₂
  have h₃ := increasing (show 2*(d-1)<2*d by omega)
  have h₄ : 3∣a (2*d)-a (2*(d-1)) := by
    apply dvd_trans (show 3∣a 2 by decide)
    exact Nat.dvd_sub (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_right ..))
  have h₅ : a (d-1)∣a (2*(d-1)) := term_dvd (dvd_mul_left ..)
  rcases (show rise k d=1 ∨ rise k d=2 by omega) with hw|hw
  · rw [hw,mul_one] at h
    have h₆ : a (d-1)∣a (2*d)-2 := by
      refine ⟨2*(z+1),?_⟩
      rw [mul_left_comm,mul_add,mul_one,mul_comm (a (d-1))]
      omega
    have := Nat.le_of_dvd (show 0<a (2*d)-2-a (2*(d-1)) by omega) (Nat.dvd_sub h₆ h₅)
    omega
  rw [hw,mul_two] at h
  have h₆ : a (d-1)∣a (2*d)-1 := by
    refine ⟨z+2,?_⟩
    rw [mul_add,mul_two,mul_comm (a (d-1))]
    omega
  have := Nat.le_of_dvd (show 0<a (2*d)-1-a (2*(d-1)) by omega) (Nat.dvd_sub h₆ h₅)
  omega

theorem double_descent (hk : 2≤k) (hd : 26≤d)
    (hu : Bad (k*d)) (he : d-1∣k*d-1) (hv : mult 2 d=2)
    (hs : rise k d≤2) (hl : a d≤2*a (d-1)) :
    Earlier (k*d) := by
  by_contra hm
  have h₃ := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 d))
  rw [mult_eq 2 d,hv] at h₃
  have h₄ : 3∣a (k*d) := (show 3∣a d by omega).trans (term_dvd (dvd_mul_left ..))
  have h₅ : ¬3∣a (d-1) := by
    intro h
    have := h.trans (term_dvd he)
    have := hu.2.2.2.2
    omega
  have hc : ¬d.Prime := by
    intro hp
    have hx : ¬2∣d := fun h => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
    exact h₅ ((show 3∣a 2 by decide).trans (term_dvd (by omega)))
  have h₀ : 3 ≤ mult 2 (d-1) := by
    have h₆ := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 (d-1)))
    rw [mult_eq 2 (d-1)] at h₆
    have := (Nat.prime_three.dvd_mul.mp h₆).resolve_right h₅
    have := mult_lower (show 0<d-1 by omega) 2
    omega
  have h₁ := double_rise_gap hk hd hc hu he hm hv hs
  have h₂ := Nat.mul_le_mul_right (a (d-1)) h₀
  rw [←mult_eq] at h₂
  rw [mult_eq 2 d,hv] at h₁
  omega

end A211384Greedy
#print axioms A211384Greedy.double_rise_gap
#print axioms A211384Greedy.double_descent
