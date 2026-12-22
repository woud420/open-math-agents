import A211384Track22FinitePowerExponentFloor

/-!
# Locating a term for any exponent ratio

The exponent of the drop is determined by the Euclidean quotient.
No restriction on the size of the larger prime is needed.
-/

namespace A211384Rounding.PowerLoss

variable {n p q r s x y z k u v b e f : ℕ}

theorem quotient_position (ho : ¬2 ∣ p*q*y) (hr : r.Prime) (hs : a (p*q*y) = r^s)
    (hp : p.Prime) (hq : q.Prime) (hl : p < q) (hy : 0 < y)
    (ha : a p = r^e) (hb : a q = r^f)
    (he : excess r (p*q*y) = excess r y) :
    a (p*q*y) = a (p*q*y - q%(p-1)*y) + r^(s-e*(f/e+1)) := by
  have hi : p*q ∣ p*q*y := Nat.dvd_mul_right ..
  have hp₃ := odd_factor ho hp (Nat.dvd_trans (Nat.dvd_mul_right ..) hi)
  have ht := prime_step (prime_iff.mpr hp) hp₃
  have ht' := prime_step (prime_iff.mpr hq) (by omega)
  have hr' := hr.one_lt
  obtain ⟨h₁,h₂,h₃,h₄⟩ := last_pair ho hr hs hp hq hy he
  have he₀ : 0 < e := by
    by_contra! h
    rw [show e = 0 by omega,pow_zero] at ha
    have := above (show 1 < p by omega)
    omega
  have hu := Nat.mod_lt f he₀
  have hk : f+e = f%e + e*(f/e+1) := by
    rw [Nat.mul_add,Nat.mul_one,← Nat.add_assoc,Nat.mod_add_div]
  have hg : r^(f%e)*a y = r^(s-e*(f/e+1)) := by
    have hx : r^s = r^(e*(f/e+1))*(r^(f%e)*a y) := by
      rw [← hs,h₃,h₁,ha,hb,← Nat.mul_assoc,← Nat.mul_assoc,← pow_add,← pow_add,
        show f+e = e*(f/e+1)+(f%e) by omega]
    have hz := (Nat.pow_dvd_pow_iff_le_right hr').mp (show r^(e*(f/e+1)) ∣ r^s from ⟨_,hx⟩)
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n:=e*(f/e+1)) hr.pos)
    rw [← hx,← pow_add,Nat.add_sub_of_le hz]
  have hpos := positive hy
  have hcost := Nat.mul_pos (Nat.pow_pos (n:=f%e) hr.pos) hpos
  have hcost' : r^(f%e)*a y < a (p-1)*a y := by
    apply Nat.mul_lt_mul_of_pos_right _ hpos
    have := Nat.pow_le_pow_right hr.pos (show f%e+1 ≤ e by omega)
    rw [pow_succ] at this
    have := Nat.mul_le_mul_left (r^(f%e)) hr'
    have := above (show 1 < p by omega)
    have := Nat.pow_pos (n:=f%e) hr.pos
    by_cases h : r^(f%e) = 1 <;> omega
  have hv : a (p-1)*a y ∣ a (p*q*y) - r^(f%e)*a y := by
    have ha' : r^e-1 ∣ r^(f+e)-r^(f%e) := by
      rw [hk,pow_add,← Nat.mul_sub_one]
      exact Nat.dvd_trans (Nat.pow_sub_one_dvd_pow_sub_one r (Nat.dvd_mul_right ..))
        (Nat.dvd_mul_left ..)
    rw [h₃,h₁,ha,hb,← Nat.mul_assoc,← pow_add,← Nat.sub_mul,show a (p-1)=r^e-1 by omega]
    exact Nat.mul_dvd_mul ha' (dvd_refl _)
  obtain ⟨hs₀,hs₁,hs₂⟩ := pair_remainder hp hp₃ hq hl
  have hj : a (p-1)*a y ∣ a (p*q*y - q%(p-1)*y) := by
    rw [← Nat.sub_mul,← h₂]
    exact divides (Nat.mul_dvd_mul hs₂ (dvd_refl _))
  have hu' := Nat.le_mul_of_pos_right p hq.pos
  have h₀ := strict_index (Nat.mul_lt_mul_of_pos_right
    (show p*(q-1) < p*q-q%(p-1) by rw [Nat.mul_sub,Nat.mul_one];omega) hy)
  rw [Nat.mul_right_comm p (q-1),Nat.sub_mul,Nat.mul_comm (p*y),h₄] at h₀
  have h₀' := strict_index (Nat.mul_lt_mul_of_pos_right
    (show p*q-q%(p-1) < p*q by omega) hy)
  rw [Nat.sub_mul] at h₀'
  have h₆ : a y ∣ a (q-1)*a (p*y) :=
    Nat.dvd_trans (divides (Nat.dvd_mul_left ..)) (Nat.dvd_mul_left ..)
  have h₇ := Nat.dvd_trans (Nat.dvd_mul_left ..) hj
  have h₈ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₀) (Nat.dvd_sub h₇ h₆)
  rw [ht',Nat.add_mul,Nat.one_mul] at h₃
  have h₅ := h₁
  rw [ht,Nat.add_mul,Nat.one_mul] at h₅
  rw [← hg]
  rcases lt_trichotomy (a (p*q*y - q%(p-1)*y)) (a (p*q*y) - r^(f%e)*a y) with hi'|hi'|hi'
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hi') (Nat.dvd_sub hv hj)
    omega
  · omega
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hi') (Nat.dvd_sub hj hv)
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.quotient_position
