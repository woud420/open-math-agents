import A211384ScaleWindows

/-!
# A smaller counterexample inside a constant interval
-/
namespace A211384Scale
open Filter OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2000

theorem at_multiple {q t v g : ℕ} (hq : 2≤q) (ht : 2≤t) (hl : 26≤q*t)
    (ha : mult q (t-1)=v) (hb : mult q t=v)
    (h₀ : g∣v*a (t-1)) (h₁ : g∣a (q*t-1))
    (hs : v*(a t-a (t-1)) ≤ g+1) : Bad (q*t) := by
  have h₂ := increasing (show q*(t-1)<q*t-1 by
    rw [Nat.mul_sub,mul_one]
    have := Nat.le_mul_of_pos_right q (by omega : 0<t)
    omega)
  have h₃ := increasing (show q*t-1<q*t by omega)
  rw [mult_eq q (t-1),ha] at h₂
  have h₄ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₂) (Nat.dvd_sub h₁ h₀)
  have h₅ : ¬(q*t).Prime := by
    intro hp
    have h₆ := Nat.mul_le_mul_left q ht
    rcases (Nat.dvd_prime hp).mp (dvd_mul_right q t) with h|h <;> omega
  refine ⟨by omega,h₅,by omega,by omega,?_⟩
  rw [Nat.mul_sub,←hb,←mult_eq q t,hb] at hs
  omega

theorem inside {q b e t : ℕ} (hq : 2≤q) (hb : 2≤b) (ht : b<t) (he : t<e)
    (hl : 26≤q*t) (hp : t.Prime)
    (h : ∀ j, b≤j → j≤e → mult q j=mult q e)
    (hs : mult q e ≤ (a (q*(t-1))).gcd (a (q*t-1))+1) :
    Bad (q*t) ∧ q*t<q*e := by
  have h₀ := h (t-1) (by omega) (by omega)
  have h₁ := Nat.gcd_dvd_left (a (q*(t-1))) (a (q*t-1))
  have h₂ := mult_eq q (t-1)
  rw [h₀] at h₂
  refine ⟨at_multiple hq (by omega) hl h₀ (h t ht.le he.le)
    (h₁.trans (dvd_of_eq h₂)) (Nat.gcd_dvd_right ..) ?_,
    Nat.mul_lt_mul_of_pos_left he (by omega)⟩
  rwa [OMA.A211384.prime_increment t (by omega) hp,Nat.add_sub_cancel_left,mul_one]

end A211384Scale
#print axioms A211384Scale.at_multiple
#print axioms A211384Scale.inside
