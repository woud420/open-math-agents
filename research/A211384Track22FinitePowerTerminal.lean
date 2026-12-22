import A211384Track22FinitePowerExcess

/-!
# Two terminal prime factors above an arbitrary cofactor

Suppose the excess has the same value at y and n = pqy.
The relevant identities at p*y and at the upper endpoint now
follow by monotonicity. No condition on the excess at 1 is needed.
-/

namespace A211384Rounding.PowerLoss

variable {n p q r s x y z k u v b e f : ℕ}

theorem last_equal (h : 0 < n) (ho : ¬2 ∣ n) (hr : r.Prime)
    (hs : a n = r^s) (hp : p.Prime) (hd : p*y ∣ n)
    (he : excess r (p*y) = excess r y) :
    a (p*y) = a p*a y := by
  have hl := Nat.pos_of_dvd_of_pos hd h
  have hi := Nat.dvd_trans (Nat.dvd_mul_right ..) hd
  have hj := Nat.dvd_trans (Nat.dvd_mul_left ..) hd
  have hm := mass_le h ho hr hs hd
  have hm' := mass_le h ho hr hs hj
  unfold excess at he
  rw [mass_mul r hp.pos (Nat.pos_of_mul_pos_left hl),mass_prime r hp] at he hm
  rw [ExactFactors.weight_eq hr hs hd,ExactFactors.weight_eq hr hs hi,ExactFactors.weight_eq hr hs hj,
    ← pow_add,show ExactFactors.weight r (p*y) =
      ExactFactors.weight r p + ExactFactors.weight r y by omega]

theorem last_pair (ho : ¬2 ∣ p*q*y) (hr : r.Prime) (hs : a (p*q*y) = r^s)
    (hp : p.Prime) (hq : q.Prime) (hy : 0 < y)
    (he : excess r (p*q*y) = excess r y) :
    a (p*y) = a p*a y ∧ a ((p-1)*y) = a (p-1)*a y ∧
      a (p*q*y) = a q*a (p*y) ∧ a ((q-1)*(p*y)) = a (q-1)*a (p*y) := by
  have hn := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hy
  have hd : q*(p*y) ∣ p*q*y := by rw [Nat.mul_left_comm,← Nat.mul_assoc]
  have hc := Nat.dvd_trans (Nat.dvd_mul_left ..) hd
  have hu := excess_mono hn ho hr hs (Nat.dvd_mul_left ..) hc
  have hv := excess_mono hn ho hr hs hc (dvd_refl _)
  have ha := last_equal hn ho hr hs hp hc (by omega)
  have hb := last_equal hn ho hr hs hq hd
    (by rw [Nat.mul_left_comm,← Nat.mul_assoc];omega)
  have hp₃ := odd_factor ho hp (Nat.dvd_trans (Nat.dvd_mul_right ..) hc)
  have hq₃ := odd_factor ho hq (Nat.dvd_trans (Nat.dvd_mul_right ..) hd)
  refine ⟨ha,prev_exact hp hp₃ hy (power_cop hp hp₃ hr hs hc) ha,?_,
    prev_exact hq hq₃ (Nat.mul_pos hp.pos hy) (power_cop hq hq₃ hr hs hd) hb⟩
  rwa [Nat.mul_left_comm,← Nat.mul_assoc] at hb

theorem last_location (ho : ¬2 ∣ p*q*y) (hr : r.Prime) (hs : a (p*q*y) = r^s)
    (hp : p.Prime) (hq : q.Prime) (hl : p < q) (hy : 0 < y)
    (ha : a p = r^e) (hb : a q = r^f) (hf : e < f) (hu : f < 2*e)
    (he : excess r (p*q*y) = excess r y) :
    a (p*q*y) = a (p*q*y - q%(p-1)*y) + r^(s-2*e) := by
  have hi : p*q ∣ p*q*y := Nat.dvd_mul_right ..
  have hp₃ := odd_factor ho hp (Nat.dvd_trans (Nat.dvd_mul_right ..) hi)
  have ht := prime_step (prime_iff.mpr hp) hp₃
  have ht' := prime_step (prime_iff.mpr hq) (by omega)
  have hr' := hr.one_lt
  obtain ⟨h₁,h₂,h₃,h₄⟩ := last_pair ho hr hs hp hq hy he
  have hg : r^(f-e)*a y = r^(s-2*e) := by
    have hx : r^s = r^(2*e)*(r^(f-e)*a y) := by
      rw [← hs,h₃,h₁,ha,hb,← Nat.mul_assoc,← Nat.mul_assoc,← pow_add,← pow_add,
        show f+e = 2*e+(f-e) by omega]
    have hz := (Nat.pow_dvd_pow_iff_le_right hr').mp (show r^(2*e) ∣ r^s from ⟨_,hx⟩)
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n:=2*e) hr.pos)
    rw [← hx,← pow_add,Nat.add_sub_of_le hz]
  have hpos := positive hy
  have hcost := Nat.mul_pos (Nat.pow_pos (n:=f-e) hr.pos) hpos
  have hcost' : r^(f-e)*a y < a (p-1)*a y := by
    apply Nat.mul_lt_mul_of_pos_right _ hpos
    have := Nat.pow_le_pow_right hr.pos (show f-e+1 ≤ e by omega)
    rw [pow_succ] at this
    have := Nat.mul_le_mul_left (r^(f-e)) hr'
    have := one_lt_pow₀ hr' (show f-e ≠ 0 by omega)
    omega
  have hv : a (p-1)*a y ∣ a (p*q*y) - r^(f-e)*a y := by
    have ha' : r^e-1 ∣ r^(f+e)-r^(f-e) := by
      rw [show f+e = (f-e)+(e*2) by omega,pow_add,← Nat.mul_sub_one]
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
  rcases lt_trichotomy (a (p*q*y - q%(p-1)*y)) (a (p*q*y) - r^(f-e)*a y) with hi'|hi'|hi'
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hi') (Nat.dvd_sub hv hj)
    omega
  · omega
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hi') (Nat.dvd_sub hj hv)
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.last_location
