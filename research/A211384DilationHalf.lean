import A211384DilationTwin
import A211384ScaleSinglePrime

/-!
# At half the smaller index the common divisor must already exceed the available factor
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {i x y z d e g P q j : ℕ}

theorem Surplus.missing_factor (h : Surplus d i z g P) :
    ¬(a d).gcd (a z)∣P := by
  have h₀ := h.base
  have h₁ : missing (a d) (a z)∣mult d z := by
    apply (lift_iff (pos _ (by omega : 0 < d))).mp
    rw [mul_comm,←mult_eq]
    exact term_dvd (dvd_mul_right ..)
  intro hh
  have h₂ := Nat.mul_dvd_mul h₁ hh
  rw [missing,Nat.div_mul_cancel (Nat.gcd_dvd_left ..)] at h₂
  exact h.missed h₂

theorem Surplus.half (h : Surplus d i z g P) : 2*d ≤ i := by
  have h₀ := h.proper
  obtain ⟨k,hk⟩ := h.divides
  have hk' : 2≤k := by
    by_contra! hh
    have := Nat.mul_le_mul_left d (show k≤1 by omega)
    rw [mul_one] at this
    omega
  rw [mul_comm,hk]
  exact Nat.mul_le_mul_left d hk'

theorem Surplus.power (h : Surplus d i z g P)
    (hg : g∣a z) (hp : P∣a z) (hq : q.Prime) (hz : a z=q^j) :
    q*P∣a d ∧ q*P∣a z ∧ q∣a d/M d := by
  have h₀ := h.missing_factor
  have h₁ := Nat.gcd_dvd_right (a d) (a z)
  obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow hq).mp (h₁.trans (dvd_of_eq hz))
  obtain ⟨c,_,hc⟩ := (Nat.dvd_prime_pow hq).mp (hp.trans (dvd_of_eq hz))
  have hl : c<b := by
    by_contra! hh
    exact h₀ (by rw [hb,hc];exact pow_dvd_pow q hh)
  have h₂ : q*P∣(a d).gcd (a z) := by
    rw [hb,hc,←pow_succ']
    exact pow_dvd_pow q hl
  obtain ⟨r,hr,hrd,hrz⟩ := h.prime
  have h₃ : r∣q^j := hrz.trans ((Nat.div_dvd_of_dvd hg).trans (dvd_of_eq hz))
  have h₄ := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h₃)
  exact ⟨h₂.trans (Nat.gcd_dvd_left ..),h₂.trans h₁,h₄ ▸ hrd⟩

theorem LightPair.half_witness (h : LightPair x y) (ho : y≤x) :
    let P := incrementAt x*incrementAt y
    ∃ d e, 2≤d ∧ 2≤e ∧ 2*d<y ∧ 2*e<y ∧ d.lcm e<y ∧
      ¬(a d).gcd (a x)∣P ∧ ¬(a e).gcd (a (x-1))∣P := by
  intro P
  obtain ⟨i,hi,hr⟩ := h.first_row ho
  obtain ⟨d,e,_,_,hd,he,_⟩ := hr.twin
  have h₀ := Nat.lcm_dvd hd.divides he.divides
  have h₁ := Nat.le_of_dvd (show 0 < i by have := hr.base;omega) h₀
  exact ⟨d,e,hd.base,he.base,hd.half.trans_lt hi,he.half.trans_lt hi,h₁.trans_lt hi,
    hd.missing_factor,he.missing_factor⟩

end A211384Global
#print axioms A211384Global.Surplus.power
#print axioms A211384Global.LightPair.half_witness
