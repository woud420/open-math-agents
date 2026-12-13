import A211384SplitFinal

/-!
# The gcd between the upper half term and the predecessor

For E=g*s, Y=t*s*F and P=E*L write g*L=t*F+d.
Reducing modulo g*L bounds H in terms of g alone if F is large.
-/

namespace A211384Split
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2400000

theorem carry_gcd {g s t F d H X : ℕ}
    (hg : 0<g) (ht : 0<t) (hh : 0<H) (hd : 0<d) (hd' : d≤3*g)
    (hc : H.Coprime g) (hs : g*s=F+1) (hx : X=s*(t*F)+1)
    (hv : t*F+d∣d*(X*H+1)) (hb : 36*g^3*H≤F) :
    H*d^2+g*t*(H+1)=d*t*H ∧ H≤g^2+3*g+2 := by
  have h₁ : d*(H*d^2+g*t*(H+1)) ≡ d*(d*t*H) [MOD t*F+d] := by
    have h₀ : d*(X*H+1)*(g*t)+(t*F+d)*(d*H*d)+d*(d*t*H)=
        (t*F+d)*(d*H*(t*F+t))+d*(H*d^2+g*t*(H+1)) := by
      rw [hx]
      linear_combination d*t^2*F*H*hs
    have h₂ := (Nat.dvd_add (dvd_mul_of_dvd_left hv (g*t))
      (dvd_mul_right (t*F+d) (d*H*d))).modEq_zero_nat.add_right (d*(d*t*H))
    have h₃ := (dvd_mul_right (t*F+d) (d*H*(t*F+t))).modEq_zero_nat.add_right
      (d*(H*d^2+g*t*(H+1)))
    rw [h₀,zero_add] at h₂
    rw [zero_add] at h₃
    exact h₃.symm.trans h₂
  have h₂ := Nat.mul_le_mul_left t hb
  have h₃ := Nat.pow_le_pow_right hg (by decide : 2≤3)
  have h₄ := Nat.mul_le_mul_right (g^2) ht
  have h₅ := Nat.mul_le_mul_left (g^2*t) hh
  have h₆ := Nat.mul_le_mul_left (g^3*H) ht
  have h₇ : d*(H*d^2+g*t*(H+1))≤3*g*(H*(3*g)^2+g*t*(H+1)) :=
    Nat.mul_le_mul hd' (Nat.add_le_add (Nat.mul_le_mul_left H (Nat.pow_le_pow_left hd' _)) le_rfl)
  have h₈ : d*(d*t*H)≤3*g*(3*g*t*H) :=
    Nat.mul_le_mul hd' (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd'))
  have h₉ := Nat.mul_le_mul_right (t*H) h₃
  have he := Nat.eq_of_mul_eq_mul_left hd (h₁.eq_of_lt_of_lt
    (by nlinarith only [h₂,h₅,h₆,h₇,h₉,hd]) (by nlinarith only [h₂,h₈,h₉,hd]))
  refine ⟨he,?_⟩
  have h₁₀ : g<d := by
    by_contra! hn
    have := Nat.mul_le_mul_right (t*H) hn
    nlinarith only [he,this,Nat.mul_pos hg ht,Nat.zero_le (H*d^2)]
  have hv' : H∣g*t := by
    have h₁₂ : H∣H*(d^2+g*t)+g*t := by
      rw [show H*(d^2+g*t)+g*t=d*t*H by linear_combination he]
      exact dvd_mul_left ..
    exact (Nat.dvd_add_right (dvd_mul_right ..)).mp h₁₂
  have h₁₁ := Nat.le_of_dvd ht (hc.dvd_of_dvd_mul_left hv')
  have h₁₂ : H*d≤d^2+g+g*H := by
    apply Nat.le_of_mul_le_mul_right _ ht
    nlinarith only [he,Nat.mul_le_mul_right (d^2) h₁₁]
  have h₁₃ : d^2+g+(g^2+3*g+2)*g≤(g^2+3*g+2)*d := by
    have h₁₄ : d≤g^2+2*g+1 := by nlinarith only [hd',hg]
    have h₁₅ := mul_nonneg (sub_nonneg.mpr
      (show (g:ℤ)+1≤d by omega)) (sub_nonneg.mpr (show (d:ℤ)≤(g:ℤ)^2+2*g+1 by exact_mod_cast h₁₄))
    zify
    nlinarith only [h₁₅]
  by_contra! hn
  have h₁₄ := mul_pos (sub_pos.mpr (show (g:ℤ)^2+3*g+2<H by exact_mod_cast hn))
    (sub_pos.mpr (show (g:ℤ)<d by omega))
  zify at h₁₂ h₁₃
  nlinarith only [h₁₂,h₁₃,h₁₄]

#print axioms carry_gcd
end A211384Split
