import A211384UniversalTwo
import A211384GlobalTriple
import A211384TriCofactors

/-!
# Prime reduced numerator forces a smaller doubling quotient
-/

namespace A211384Tri
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Edge A211384Prong
set_option maxHeartbeats 3000000

open A211384Universal.Budget

variable {n p q z r : ℕ}

theorem prime_top_dvd (h : TwoBases p q z) (hp : 5 ≤ p) (hl : r ≤ 2)
    (hb : (top p q z).Prime) (ha : a (p*q*z) = r * M (p*q*z))
    (hv : mult 2 (p*q*z)=2) :
    mult 2 (q*z) ∣ 2*r := by
  have hs := Nat.mul_pos h.2.1.pos h.2.2.1
  have h₀ : a (2*(p*q*z)) = (2*r*top p q z)*a (q*z) := by
    rw [mult_eq 2 (p*q*z),hv,ha,top_eq h,←mul_assoc,←mul_assoc]
  have h₁ := term_dvd (Nat.mul_dvd_mul_left 2
    (show q*z ∣ p*q*z by rw [mul_assoc];exact dvd_mul_left ..))
  rw [h₀,mult_eq 2 (q*z)] at h₁
  have h₂ := Nat.dvd_of_mul_dvd_mul_right (pos _ hs) h₁
  have h₃ := A211384Global.triple (show 0 < 2*(q*z) by omega)
  have h₄ : 3*(2*(q*z)) < 2*(p*q*z) := by
    rw [mul_assoc p q z]
    have := Nat.mul_le_mul_right (q*z) hp
    omega
  have h₅ := h₃.trans_lt (increasing h₄)
  rw [h₀,mult_eq 2 (q*z),←mul_assoc] at h₅
  have h₆ := Nat.lt_of_mul_lt_mul_right h₅
  have h₇ : 2*r*top p q z ≤ 4*top p q z :=
    Nat.mul_le_mul_right _ (by omega)
  have h₈ : ¬ top p q z ∣ mult 2 (q*z) :=
    fun hh => by have := Nat.le_of_dvd (show 0 < mult 2 (q*z) by
      have := mult_lower hs 2; omega) hh; omega
  exact (hb.coprime_iff_not_dvd.mpr h₈).symm.dvd_of_dvd_mul_right h₂

theorem prime_top_drop (h : TwoBases p q z) (hp : 5 ≤ p) (hn : 8 ≤ p*q*z)
    (hb : (top p q z).Prime) (hv : mult 2 (p*q*z)=2)
    (hw : 2 < mult 2 (p*q*z-1)) :
    mult 2 (q*z)=2 ∨ (mult 2 (q*z)=4 ∧
      a (p*q*z)=2*M (p*q*z) ∧ mult 2 (p*q*z-1)=3) := by
  have h₀ := mult_lower (Nat.mul_pos h.2.1.pos h.2.2.1) 2
  rcases (sharp_drop hn hv hw).2 with he|⟨he,he',_⟩
  · have h₁ := prime_top_dvd h hp (by decide : 1 ≤ 2) hb (by simpa) hv
    have := Nat.le_of_dvd (by decide : 0<2*1) h₁
    exact .inl (by omega)
  have h₁ := prime_top_dvd h hp le_rfl hb he hv
  have := Nat.le_of_dvd (by decide : 0<2*2) h₁
  have hh : mult 2 (q*z) ≠ 3 := by
    intro hh
    rw [hh] at h₁
    exact (by decide : ¬3∣2*2) h₁
  exact or_iff_not_imp_left.mpr fun h' => ⟨by omega,he,he'⟩

theorem prime_cost (h : TwoBases p q z) (hp : 5 ≤ p) (hn : 8 ≤ p*q*z)
    (hb : (mult p z).Prime) (hv : mult 2 (p*q*z)=2)
    (hw : 2 < mult 2 (p*q*z-1)) : top p q z=mult p z := by
  refine ((Nat.dvd_prime hb).mp (top_dvd ..)).resolve_left ?_
  intro hh
  have h₀ := top_eq h
  rw [hh,one_mul] at h₀
  have h₁ := Nat.mul_le_mul_right (a (q*z)) (hp.trans (mult_lower
    (Nat.mul_pos h.2.1.pos h.2.2.1) p))
  rw [←mult_eq,←mul_assoc p q z] at h₁
  have h₂ := pos _ (Nat.mul_pos h.2.1.pos h.2.2.1)
  rcases (drop_two hn hv hw).2.1 with he|he <;> omega

end A211384Tri
#print axioms A211384Tri.prime_top_dvd
#print axioms A211384Tri.prime_top_drop
#print axioms A211384Tri.prime_cost
