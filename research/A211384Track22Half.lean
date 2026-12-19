import A211384Track22Cut

/-!
# Evaluate the strongest possible side test at twice the true base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t : Nat}


def span (p z d : Nat) := Nat.lcm d (K p z)
def halfSide (p z d : Nat) := side (a (p*z-1)) (K p z) d (2*a z)
def reduced (p z : Nat) := (a (p*z-1)/modulus (p*z)/2+1)*K p z

theorem half_exact (hp : 1<p) (hz : 3≤z) :
    halfSide p z d = roundTo (reduced p z) (span p z d) := by
  unfold halfSide side span reduced
  rw [Nat.mul_comm 2,←Nat.mul_assoc,pitch hp (by omega),Nat.div_div_eq_div_mul]

theorem twice_lower (hp : 1<p) (hz : 3≤z) :
    Q p z ≤ 2*reduced p z := by
  rw [quotient_formula hp hz,pitch hp (by omega),reduced,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem half_zero_iff (hp : 1<p) (hz : 3≤z) (hg : d ∣ Q p z) :
    halfSide p z d=0 ↔ Q p z=span p z d ∧ K p z<Q p z := by
  have hk := pitch_pos hp (by omega : 0<z)
  have hd : span p z d ∣ Q p z := Nat.lcm_dvd hg (pitch_dvd hp hz)
  have hv := Nat.pos_of_dvd_of_pos hd (q_pos (by omega) (by omega))
  have hu := Nat.le_of_dvd (q_pos (by omega : 0<p) (by omega : 0<z)) hd
  have he := quotient_formula hp hz
  rw [pitch hp (by omega)] at he
  have hw := twice_lower hp hz
  rw [half_exact hp hz]
  have h₁ (t : Nat) : roundTo t (span p z d)=0 ↔ t<span p z d := by
    constructor
    · intro h
      exact Nat.lt_of_not_ge fun hl => by
        have := (round_ge (Nat.dvd_refl _)).mpr hl
        omega
    intro h
    rw [roundTo, Nat.div_eq_of_lt h, Nat.zero_mul]
  rw [h₁]
  constructor
  · intro h
    have hu' : Q p z=span p z d := by
      by_cases h₂ : Q p z=span p z d
      · exact h₂
      have := Nat.le_of_dvd (by omega : 0<Q p z-span p z d)
        (Nat.dvd_sub hd (Nat.dvd_refl _))
      omega
    have : K p z ≤ reduced p z :=
      Nat.le_mul_of_pos_left (K p z) (Nat.succ_pos (a (p*z-1)/modulus (p*z)/2))
    exact ⟨hu',by omega⟩
  rintro ⟨h₁,h₂⟩
  rw [←h₁,he,reduced]
  have hg' : 0<a (p*z-1)/modulus (p*z) := by
    by_cases hh : a (p*z-1)/modulus (p*z)=0
    · rw [hh,Nat.one_mul] at he
      omega
    exact Nat.pos_of_ne_zero hh
  exact Nat.mul_lt_mul_of_pos_right (by omega) hk

theorem half_third (hp : 1<p) (hz : 3≤z) (hg : d ∣ Q p z)
    (hn : 0<halfSide p z d) : Q p z≤3*halfSide p z d := by
  have hh := twice_lower hp hz
  have hd : span p z d ∣ Q p z := Nat.lcm_dvd hg (pitch_dvd hp hz)
  have hv := Nat.pos_of_dvd_of_pos hd (q_pos (by omega) (by omega))
  rw [half_exact hp hz] at hn ⊢
  have h₁ := Nat.mod_lt (reduced p z) hv
  have h₂ := Nat.mod_add_div (reduced p z) (span p z d)
  rw [Nat.mul_comm (span p z d)] at h₂
  have h₃ : span p z d ∣ roundTo (reduced p z) (span p z d) := Nat.dvd_mul_left ..
  have h₄ := Nat.le_of_dvd hn h₃
  have hu := Nat.le_of_dvd (show 0<2*(roundTo (reduced p z) (span p z d)+span p z d)-Q p z by
      unfold roundTo
      omega)
    (Nat.dvd_sub (Nat.dvd_trans (Nat.dvd_add h₃ (Nat.dvd_refl _)) (Nat.dvd_mul_left ..)) hd)
  omega

end A211384Rounding
#print axioms A211384Rounding.half_exact
#print axioms A211384Rounding.twice_lower
#print axioms A211384Rounding.half_zero_iff
#print axioms A211384Rounding.half_third
