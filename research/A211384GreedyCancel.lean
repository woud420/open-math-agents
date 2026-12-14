import A211384GreedyCriterion

/-!
# A second cancellation before reducing the scaled congruence

The missing factor is chosen minimally. Since E divides P, the
scaled difference d is coprime to r. The original divisibility
P | YV then forces r | c when the quadratic holds.
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem cancel {r E Y P V t f d c G H : ℕ}
    (hr : 0<r) (hd : 0<d) (he : 0<E)
    (hm : r=missing E Y) (hc : E=c*f+G) (hcY : c∣Y)
    (hP : E∣P) (hy : r*Y=E*(f*t)) (hp : r*P=r*Y+E*d)
    (hv : V=(Y+1)*H+1) (hw : P∣Y*V)
    (h : d*(t*(G*H))=t*(r*(H+1))+c*d^2*H) :
    r∣c ∧ r∣H+1 := by
  have h₀ : r∣V := by rw [hm];exact (lift_iff he).mp (hP.trans hw)
  have h₁ : H.Coprime r := by
    apply Nat.Coprime.of_dvd_right h₀
    rw [hv];simp
  have h₂ : r.Coprime d := by
    let g := E.gcd Y
    have hg : 0<g := Nat.gcd_pos_of_pos_left _ he
    have ha : g*r=E := by rw [hm]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
    have hb : P=Y+g*d := by
      apply Nat.eq_of_mul_eq_mul_left hr
      rw [hp,mul_add,←mul_assoc,mul_comm r g,ha]
    have h₃ : r.Coprime (Y/g) := by rw [hm];exact Nat.coprime_div_gcd_div_gcd hg
    have h₄ : r∣Y/g+d := by
      apply Nat.dvd_of_mul_dvd_mul_left hg
      rw [ha,mul_add,Nat.mul_div_cancel' (show g∣Y from Nat.gcd_dvd_right ..),←hb]
      exact hP
    have h₅ : r.gcd d∣Y/g := (Nat.dvd_add_left (Nat.gcd_dvd_right r d)).mp
      ((Nat.gcd_dvd_left r d).trans h₄)
    exact (h₃.of_dvd_left (Nat.gcd_dvd_left r d)).eq_one_of_dvd h₅
  have h₃ : r*P=E*(f*t+d) := by rw [hp,hy,mul_add]
  have h₄ := Nat.mul_dvd_mul (dvd_refl r) hw
  rw [h₃,←mul_assoc,hy,mul_assoc E] at h₄
  have h₅ := Nat.dvd_of_mul_dvd_mul_left he h₄
  have h₆ : f*t+d∣d*V := by
    have := dvd_mul_right (f*t+d) V
    rwa [add_mul,Nat.dvd_add_right h₅] at this
  have h₇ : f*t+d∣d*P*H := by
    apply dvd_mul_of_dvd_left
    obtain ⟨L,hL⟩ := hP
    rw [hL,mul_left_comm] at h₃
    have hL' := Nat.eq_of_mul_eq_mul_left he h₃
    have h₈ : r∣E := ⟨E.gcd Y, by rw [hm,mul_comm]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)).symm⟩
    rw [hL,←hL']
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul h₈ dvd_rfl) _
  have h₈ : d*t*r*(P*H)=d*t*r*V+c*d^2*H*(f*t+d) := by
    rw [hv]
    linear_combination d*t*H*hp + d^2*t*H*hc + d*h
  have h₉ : r*(f*t+d)∣c*d^2*H*(f*t+d) := by
    have h₁₀ : r*(f*t+d)∣d*t*r*(P*H) := by
      rw [show d*t*r*(P*H)=r*(t*(d*P*H)) by ring]
      exact Nat.mul_dvd_mul dvd_rfl (dvd_mul_of_dvd_right h₇ _)
    have h₁₁ : r*(f*t+d)∣d*t*r*V := by
      rw [show d*t*r*V=r*(t*(d*V)) by ring]
      exact Nat.mul_dvd_mul dvd_rfl (dvd_mul_of_dvd_right h₆ _)
    rwa [h₈,Nat.dvd_add_right h₁₁] at h₁₀
  have h₁₀ := Nat.dvd_of_mul_dvd_mul_right (show 0<f*t+d by omega) h₉
  have h₁₁ := (h₂.pow_right 2).dvd_of_dvd_mul_right (h₁.symm.dvd_of_dvd_mul_right h₁₀)
  refine ⟨h₁₁,?_⟩
  have h₁₂ : r∣Y := by
    exact h₁₁.trans hcY
  rw [hv,add_mul,one_mul,add_assoc,Nat.dvd_add_right (dvd_mul_of_dvd_left h₁₂ _)] at h₀
  exact h₀

#print axioms cancel
end A211384Greedy
