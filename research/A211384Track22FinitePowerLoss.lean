import A211384Track22FiniteOrbitEven
import Mathlib.Data.Nat.Prime.Basic

/-!
# Exact loss at a product whose term is a prime power

A shortfall by a factor r^j forces divisibility by r^j throughout
two intervals of earlier terms. This also bounds both rounding gaps.
-/

namespace A211384Rounding.PowerLoss

variable {x d r s i j t u w k n : ℕ}

theorem strict_index (h : i < d) : a i < a d := by
  have := gap h.le
  omega

theorem ordered_dvd (hr : r.Prime) (hs : a n = r^s)
    (hi : i ∣ n) (hd : d ∣ n) (hle : i ≤ d) : a i ∣ a d := by
  have e := divides hi
  have f := divides hd
  rw [hs] at e f
  obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow hr).mp e
  obtain ⟨c,_,hc⟩ := (Nat.dvd_prime_pow hr).mp f
  have h := term_mono hle
  rw [hb,hc] at h ⊢
  exact Nat.pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hr.one_lt).mp h)

theorem modulus_below (hd : 1 < d) (hr : r.Prime) (ht : a d = r^t) :
    modulus d ≤ a (d-1) := by
  have h : modulus d ∣ a (d / d.minFac) := by
    apply (part_spec d d _).mpr
    intro i hi hid hi'
    have hp := d.minFac_prime (by omega)
    have hk := Nat.div_dvd_of_dvd (Nat.minFac_dvd d)
    apply ordered_dvd hr ht hi' hk
    have hmul := Nat.mul_div_cancel' hi'
    have hc : 1 < d / i := by
      by_contra! e
      have := Nat.mul_le_mul_left i e
      rw [Nat.mul_one,hmul] at this
      omega
    have hmin := Nat.minFac_le_of_dvd hc (Nat.div_dvd_of_dvd hi')
    apply (Nat.le_div_iff_mul_le hp.pos).mpr
    exact (Nat.mul_le_mul_left i hmin).trans hmul.le
  have hp := d.minFac_prime (by omega)
  have hl : d / d.minFac < d := Nat.div_lt_self (by omega) hp.one_lt
  have hpos := Nat.div_pos (Nat.minFac_le (by omega : 0 < d)) hp.pos
  exact (Nat.le_of_dvd (positive hpos) h).trans (term_mono (by omega))

theorem double_prev (hd : 3 ≤ d) (hr : r.Prime) (ht : a d = r^t) :
    a d ≤ 2 * a (d-1) := by
  have := modulus_below (by omega) hr ht
  have := step_le hd
  omega

/-- At index x*i, both required multiples occur before a(x*d). -/
theorem crossing (hx : 0 < x) (hi : 0 < i) (hid : i < d) :
    a x * a i < Nat.gcd (a x) (a i) * a (x*d) := by
  have hl := Nat.lcm_dvd
    (divides (Nat.dvd_mul_right x i)) (divides (Nat.dvd_mul_left i x))
  have he := Nat.le_of_dvd (positive (Nat.mul_pos hx hi)) hl
  rw [← Nat.gcd_mul_lcm]
  exact Nat.mul_lt_mul_of_pos_left
    (lt_of_le_of_lt he (strict_index (Nat.mul_lt_mul_of_pos_left hid hx)))
      (Nat.gcd_pos_of_pos_left _ (positive hx))

/-- All sufficiently large terms immediately to the left share the loss. -/
theorem tail_dvd (hx : 0 < x) (hi : 0 < i) (hid : i < d)
    (hr : r.Prime) (hu : a x = r^u)
    (hj : r^(j+1) * a (x*d) ≤ a x * a d) (hi' : a d ≤ r * a i) :
    r^(j+1) ∣ Nat.gcd (a x) (a i) := by
  have hg := Nat.gcd_dvd_left (a x) (a i)
  rw [hu] at hg
  obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow hr).mp hg
  rw [← hu] at hb
  rw [hb]
  apply Nat.pow_dvd_pow
  by_contra! h
  have hh := crossing hx hi hid
  rw [hb] at hh
  have he := Nat.mul_lt_mul_of_pos_left hh hr.pos
  rw [← Nat.mul_assoc r (r^b),← pow_succ',Nat.mul_left_comm r (a x)] at he
  have hl := Nat.mul_le_mul_right (a (x*d)) (Nat.pow_le_pow_right hr.pos
    (by omega : b+1 ≤ j+1))
  exact (not_lt_of_ge (hj.trans (Nat.mul_le_mul_left _ hi')))
    (lt_of_lt_of_le he hl)

theorem prev_dvd (hx : 0 < x) (hd : 3 ≤ d)
    (hr : r.Prime) (hu : a x = r^u) (ht : a d = r^t)
    (hj : r^(j+1) * a (x*d) ≤ a x * a d) :
    r^(j+1) ∣ a (d-1) := by
  have hb := (double_prev hd hr ht).trans (Nat.mul_le_mul_right _ hr.two_le)
  exact Nat.dvd_trans (tail_dvd hx (by omega) (by omega) hr hu hj hb)
    (Nat.gcd_dvd_right ..)

theorem two_gaps (hx : 3 ≤ x) (hd : 3 ≤ d) (hr : r.Prime) (hs : a (x*d) = r^s)
    (hj : r^(j+1) * a (x*d) ≤ a x * a d) :
    r^(j+1) ∣ Nat.gcd (a x - a (x-1)) (a d - a (d-1)) := by
  have hv := divides (Nat.dvd_mul_right x d)
  have hw := divides (Nat.dvd_mul_left d x)
  rw [hs] at hv hw
  obtain ⟨u,_,hu⟩ := (Nat.dvd_prime_pow hr).mp hv
  obtain ⟨t,_,ht⟩ := (Nat.dvd_prime_pow hr).mp hw
  have hj' := hj
  rw [Nat.mul_comm x d,Nat.mul_comm (a x)] at hj'
  have h₁ := tail_dvd (by omega : 0 < x) (by omega : 0 < d-1) (by omega) hr hu hj
    ((double_prev hd hr ht).trans (Nat.mul_le_mul_right _ hr.two_le))
  have h₂ := tail_dvd (by omega : 0 < d) (by omega : 0 < x-1) (by omega) hr ht hj'
    ((double_prev hx hr hu).trans (Nat.mul_le_mul_right _ hr.two_le))
  exact Nat.dvd_gcd (Nat.dvd_sub (Nat.dvd_trans h₁ (Nat.gcd_dvd_left ..))
    (Nat.dvd_trans h₂ (Nat.gcd_dvd_right ..)))
    (Nat.dvd_sub (Nat.dvd_trans h₂ (Nat.gcd_dvd_left ..))
    (Nat.dvd_trans h₁ (Nat.gcd_dvd_right ..)))

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.tail_dvd
#print axioms A211384Rounding.PowerLoss.two_gaps
