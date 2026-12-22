import A211384Track22FinitePowerTower

/-!
# The exact square jump and growth at higher exponents

Write X = a(p), for an odd prime p. If a(p²) is a prime power,
the jump is a divisor g of X and a(p²) = g X^m for some m ≥ 2.
This includes both endpoints g = 1 and g = X.
-/

namespace A211384Rounding.PowerLoss

variable {p r t s i k v u x d g R : ℕ}

theorem square_bounds (hp : p.Prime) (hp₃ : 3 ≤ p) :
    a p * a (p-1) < a (p^2-1) ∧ a (p^2) ≤ a (p^2-1) + a p := by
  have hp₁ := prime_step (prime_iff.mpr hp) hp₃
  have hc : (a p).Coprime (a (p-1)) := by
    rw [hp₁]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have hd := hc.mul_dvd_of_dvd_of_dvd (divides (Nat.dvd_mul_right p (p-1)))
    (divides (Nat.dvd_mul_left (p-1) p))
  have hh : p < p*p := by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
  have hm : modulus (p^2) ∣ a p := by
    apply (part_spec _ _ _).mpr
    intro i _ hlt hdv
    obtain ⟨j,_,he⟩ := (Nat.dvd_prime_pow hp).mp hdv
    rw [he] at hlt ⊢
    have hj := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
    exact divides (by simpa using Nat.pow_dvd_pow p (show j ≤ 1 by omega))
  have hu := step_le (show 3 ≤ p^2 by rw [sq]; omega)
  have := Nat.le_of_dvd (positive hp.pos) hm
  exact ⟨lt_of_le_of_lt (Nat.le_of_dvd (positive (Nat.mul_pos hp.pos (by omega))) hd)
    (strict_index (by rw [sq,Nat.mul_sub,Nat.mul_one];omega)), by omega⟩

theorem square_gap (hp : p.Prime) (hp₃ : 3 ≤ p) (hr : r.Prime)
    (ht : a p = r^t) (hs : a (p^2) = r^s) :
    ∃ g m : ℕ, 0 < g ∧ g ∣ a p ∧ 2 ≤ m ∧
      a (p^2) = g * a p^m ∧ a (p^2-1) = g * (a p^m-1) := by
  have h₁ := prime_step (prime_iff.mpr hp) hp₃
  have hap := above hp.one_lt
  have ht₀ : 0 < t := by
    by_contra! h
    rw [show t=0 by omega,pow_zero] at ht
    omega
  have hts : t < s := (Nat.pow_lt_pow_iff_right hr.one_lt).mp (by
    rw [← ht,← hs]
    exact strict_index (by simpa [sq] using Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos))
  have h₀ := strict_index (show p^2-1 < p^2 from Nat.sub_lt (Nat.pow_pos hp.pos) (by decide))
  obtain ⟨hl,hu⟩ := square_bounds hp hp₃
  let G := a (p^2) - a (p^2-1)
  have he : a (p^2) = a (p^2-1) + G := by unfold G;omega
  have hG : 1 ≤ G ∧ G ≤ a p := by omega
  have hdv : a (p-1) ∣ a (p^2-1) :=
    divides (by simpa using Nat.pow_sub_one_dvd_pow_sub_one p (Nat.one_dvd 2))
  have hz : r^t - 1 ∣ r^s - G := by
    rw [← ht,← hs,h₁,Nat.add_sub_cancel,he,Nat.add_sub_cancel]
    exact hdv
  have hh : (G-1) % (r^t-1) = r^(s%t)-1 := by
    rw [← Nat.pow_sub_one_mod_pow_sub_one]
    apply (Nat.modEq_iff_dvd' (by omega : G-1 ≤ r^s-1)).mpr
    rwa [show r^s-1-(G-1)=r^s-G by omega]
  obtain ⟨j,m,hj,hsm,hG'⟩ :
      ∃ j m : ℕ, j ≤ t ∧ s = j+t*m ∧ G = r^j := by
    by_cases h : G = a p
    · rw [h,ht,Nat.mod_self] at hh
      have heq : s % t = 0 := by
        apply Nat.pow_right_injective hr.two_le
        change r^(s%t) = r^0
        rw [pow_zero]
        have := Nat.one_le_pow (s%t) r hr.pos
        omega
      have hdiv : 0 < s/t := Nat.div_pos hts.le ht₀
      refine ⟨t,s/t-1,Nat.le_refl _,?_,h.trans ht⟩
      rw [Nat.mul_sub,Nat.mul_one]
      have := Nat.div_add_mod s t
      omega
    rw [Nat.mod_eq_of_lt (by omega : G-1 < r^t-1)] at hh
    have := Nat.one_le_pow (s%t) r hr.pos
    exact ⟨s%t,s/t,(Nat.mod_lt s ht₀).le,(Nat.mod_add_div s t).symm, by omega⟩
  have hd : G ∣ a p := by rw [ht,hG'];exact Nat.pow_dvd_pow _ hj
  have ha : a (p^2) = G * a p^m := by rw [hs,hG',ht,← pow_mul,← pow_add,hsm]
  have hb : a (p^2-1) = G * (a p^m-1) := by rw [Nat.mul_sub,Nat.mul_one,← ha];omega
  have hm : 2 ≤ m := by
    by_contra! h
    have hle := Nat.pow_le_pow_right (positive hp.pos) (show m ≤ 1 by omega)
    rw [pow_one] at hle
    have hw := Nat.mul_le_mul hG.2 (show a p^m-1 ≤ a (p-1) by omega)
    omega
  exact ⟨G,m,hG.1,hd,hm,ha,hb⟩

theorem shift_lower (hx : 0 < x) (hd : 1 < d) (hg : 0 < g)
    (hb : a (d-1) = g * (R-1)) (hc : r.Coprime (R-1))
    (h₁ : g ∣ a x) (h₂ : a x ∣ r^u) : a x * R ≤ a (x*d) := by
  obtain ⟨t,ht⟩ := h₁
  have h₃ := Nat.dvd_trans (Nat.dvd_mul_left t g) (ht ▸ h₂ : g * t ∣ r^u)
  exact (lower hd hx hg hb ht ((hc.pow_left _).of_dvd_left h₃)).1

theorem base_coprime (hr : r.Prime) (ht : a p = r^t) (ht₀ : 0 < t)
    (hi : 0 < i) : r.Coprime (a p^i-1) := by
  rw [ht,← pow_mul]
  have hl : 0 < t*i := Nat.mul_pos ht₀ hi
  have hh : 1 < r^(t*i) := one_lt_pow₀ hr.one_lt hl.ne'
  exact (cop_prev hh).of_dvd_left (dvd_pow_self r hl.ne')

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.square_gap
#print axioms A211384Rounding.PowerLoss.shift_lower
