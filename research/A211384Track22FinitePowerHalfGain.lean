import A211384Track22FinitePowerPeriod

/-!
# The square exponent contributes once per pair

The exponent m comes from the actual greedy jump at p².
The next bounds do not assume the p² step is a unit.
-/

namespace A211384Rounding.PowerLoss

variable {p r t s m i k v u x d g R : ℕ}

theorem half_gain (hp : p.Prime) (hr : r.Prime)
    (ht : a p = r^t) (ht₀ : 0 < t) (hg : 0 < g) (hm : 2 ≤ m)
    (hg' : g ∣ a p) (hb : a (p^2-1) = g * (a p^m-1))
    (hx : p ∣ x) (hx₀ : 0 < x) (hx' : a x ∣ r^s) :
    a x * a p^m ≤ a (x * p^2) :=
  shift_lower hx₀ (one_lt_pow₀ hp.one_lt (by decide : 2 ≠ 0))
    hg hb (base_coprime hr ht ht₀ (by omega : 0 < m))
    (Nat.dvd_trans hg' (divides hx)) hx'

theorem even_gain (hp : p.Prime) (hr : r.Prime)
    (ht : a p = r^t) (ht₀ : 0 < t) (hg : 0 < g) (hm : 2 ≤ m)
    (hg' : g ∣ a p) (ha : a (p^2) = g * a p^m)
    (hb : a (p^2-1) = g * (a p^m-1))
    (hi : 1 ≤ i) (htop : a (p^(2*i)) ∣ r^s) :
    g * a p^(m*i) ≤ a (p^(2*i)) := by
  induction i,hi using Nat.le_induction with
  | base => simp only [Nat.mul_one,ha,le_refl]
  | succ i hi ih =>
    have hd := Nat.dvd_trans (divides (Nat.pow_dvd_pow p
      (show 2*i ≤ 2*(i+1) by omega))) htop
    have hl := half_gain hp hr ht ht₀ hg hm hg' hb
      (dvd_pow_self p (by omega : 2*i ≠ 0)) (Nat.pow_pos hp.pos) hd
    rw [Nat.mul_succ m,Nat.mul_succ 2,pow_add,pow_add,← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (ih hd)).trans hl

theorem single_gain (hp : p.Prime) (hp₃ : 3 ≤ p) (hr : r.Prime)
    (ht : a p = r^t) (ht₀ : 0 < t) (hx : 0 < x) (hx' : a x ∣ r^s) :
    a x * a p ≤ a (x*p) := by
  have h₁ := prime_step (prime_iff.mpr hp) hp₃
  have hc := base_coprime hr ht ht₀ (show 0 < 1 by decide)
  rw [pow_one] at hc
  exact shift_lower hx hp.one_lt (by decide : 0 < 1)
    (by rw [Nat.one_mul];omega) hc (Nat.one_dvd _) hx'

theorem power_at_unit (hp : p.Prime) (hp₃ : 3 ≤ p) (hr : r.Prime)
    (ht : a p = r^t) (hs : a (p^k) = r^s)
    (hu : a (p^k) = a (p^k-1)+1) : ∃ z, a (p^k) = a p^z := by
  have hdv := divides (show p-1 ∣ p^k-1 by
    simpa using Nat.pow_sub_one_dvd_pow_sub_one p (Nat.one_dvd k))
  have hh : r^t-1 ∣ r^s-1 := by
    rw [← ht,← hs,prime_step (prime_iff.mpr hp) hp₃,hu,Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact hdv
  have he := Nat.gcd_eq_left_iff_dvd.mpr hh
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at he
  have h₁ := Nat.one_le_pow t r hr.pos
  have h₂ := Nat.one_le_pow (t.gcd s) r hr.pos
  have hdiv := Nat.gcd_eq_left_iff_dvd.mp
    ((Nat.pow_right_injective hr.two_le) (show r^(t.gcd s) = r^t by omega))
  obtain ⟨z,hz⟩ := hdiv
  exact ⟨z,by rw [hs,ht,← pow_mul,hz]⟩

theorem earlier_square (hp₇ : 7 ≤ p)
    (hl : p^2 < d) (hu : a (p^2) = a (p^2-1) + 1) : Earlier d := by
  have h₁ := Nat.pow_le_pow_left hp₇ 2
  refine ⟨p^2,hl,by omega,Nat.Prime.not_prime_pow (by decide),by omega,by omega,?_⟩
  rwa [← a_eq,← a_eq]

theorem odd_gain (hp : p.Prime) (hp₇ : 7 ≤ p) (hr : r.Prime)
    (ht : a p = r^t) (hg : 0 < g) (hm : 2 ≤ m)
    (hg' : g ∣ a p) (ha : a (p^2) = g * a p^m)
    (hb : a (p^2-1) = g * (a p^m-1)) (hi : 1 ≤ i)
    (hs : a (p^(2*i+1)) = r^s)
    (hu : a (p^(2*i+1)) = a (p^(2*i+1)-1)+1)
    (hn : ¬ Earlier (p^(2*i+1))) :
    a p^(m*i+2) ≤ a (p^(2*i+1)) := by
  have ht₀ : 0 < t := by
    have := above hp.one_lt
    by_contra! h
    rw [show t=0 by omega,pow_zero] at ht
    omega
  have hx' := divides (Nat.pow_dvd_pow p (show 2*i ≤ 2*i+1 by omega))
  rw [hs] at hx'
  have hg₁ : 1 < g := by
    by_contra! h
    have hg₀ : g=1 := by omega
    rw [hg₀,Nat.one_mul] at ha hb
    have hh := positive (Nat.pow_pos (n:=2) hp.pos)
    exact hn (earlier_square hp₇ (Nat.pow_lt_pow_right hp.one_lt (by omega)) (by omega))
  have h₀ := even_gain hp hr ht ht₀ hg hm hg' ha hb hi hx'
  have h₁ := single_gain hp (by omega) hr ht ht₀ (Nat.pow_pos hp.pos) hx'
  have h₂ := (Nat.mul_le_mul_right (a p) h₀).trans h₁
  rw [← pow_succ p, Nat.mul_assoc,← pow_succ] at h₂
  obtain ⟨z,hz⟩ := power_at_unit hp (by omega) hr ht hs hu
  have hz₀ := Nat.mul_lt_mul_of_pos_right hg₁ (Nat.pow_pos (positive hp.pos) :
    0 < a p^(m*i+1))
  rw [Nat.one_mul] at hz₀
  have hz₁ := (Nat.pow_lt_pow_iff_right (show 1 < a p from
    hp.one_lt.trans (above hp.one_lt))).mp ((lt_of_lt_of_le hz₀ h₂).trans_eq hz)
  rw [hz]
  exact Nat.pow_le_pow_right (positive hp.pos) hz₁

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.even_gain
#print axioms A211384Rounding.PowerLoss.odd_gain
