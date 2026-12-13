import A211384BridgeEarly

/-!
# Clearing a small denominator at the upper half

Put p+1=2q, E=a(q)=F+G, F=a(q−1), a(p−1)=KF and a(p+1)=LE.
Write sK=tE and δ=sL−tF. A single congruence modulo tF+δ
controls t and F through two auxiliary positive integers.
-/

namespace A211384Bridge
open A211384ABC OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 1900000

theorem half_denominator {p q H s m : ℕ} (hp : p.Prime) (hq : 3≤q) (hpq : p+1=2*q)
    (hs : 0<s) (hd : a q ∣ s*(a (p-1)/a (q-1)))
    (hb : a (p^2-1)=a (p-1)*(a p*H+1))
    (hm : a (p+1)≤a (p-1)+m*a q) :
    let F := a (q-1)
    ∃ t δ : ℕ, 0<t ∧ 0<δ ∧ δ ≤ s*m ∧ s*a p=t*F*a q+s ∧
      t*F+δ ∣ δ*(a p*H+1) := by
  intro F
  have h₁ := A211384ABC.pos q (by omega)
  have h₂ := OMA.A211384.prime_increment p (by omega) hp
  have h₃ := term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩)
  obtain ⟨t,ht⟩ := hd
  have h₄ : s*a (p-1)=t*F*a q := by
    rw [mul_right_comm,mul_comm t,←ht,mul_assoc]
    exact congrArg (s*·) (Nat.div_mul_cancel h₃).symm
  have ht' : 0<t := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right
    (show 0<t*F*a q by rw [←h₄];exact Nat.mul_pos hs (A211384ABC.pos _ (by omega))))
  obtain ⟨L,hL⟩ := term_dvd (show q ∣ p+1 by rw [hpq];exact dvd_mul_left ..)
  rw [mul_comm] at hL
  have h₅ : t*F < s*L := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a q)
    rw [←h₄,mul_assoc s L,←hL]
    exact Nat.mul_lt_mul_of_pos_left (increasing (by omega)) hs
  obtain ⟨δ,hδ⟩ := Nat.exists_eq_add_of_le h₅.le
  have h₆ : δ ≤ s*m := by
    apply Nat.le_of_mul_le_mul_right _ h₁
    linarith only [Nat.mul_le_mul_left s hm,congrArg (s*·) hL,congrArg (·*a q) hδ,h₄]
  refine ⟨t,δ,ht',by omega,h₆,by rw [←h₄,h₂,mul_add,mul_one],?_⟩
  have h₇ := Nat.mul_dvd_mul_left s (term_dvd (show p+1 ∣ p^2-1 by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact dvd_mul_right ..))
  rw [hb,hL,←mul_assoc,←mul_assoc,hδ,h₄,mul_comm _ (a q),mul_comm (t*F) (a q),mul_assoc (a q)] at h₇
  have h₈ := Nat.dvd_of_mul_dvd_mul_left h₁ h₇
  apply (Nat.dvd_add_right h₈).mp
  rw [←add_mul]
  exact dvd_mul_right ..

theorem half_modulus {H X F G s t δ : ℕ}
    (hx : s*X=t*F*(F+G)+s) (hv : t*F+δ ∣ δ*(X*H+1)) :
    δ^3*H+δ*t*s+δ*t*s*H ≡ δ^2*t*G*H [MOD t*F+δ] := by
  let M := t*F+δ
  have h : δ^3*H+δ*t*s+δ*t*s*H + M*(δ*t*F*H+δ*t*G*H) =
      s*t*(δ*(X*H+1))+M*(δ^2*H)+δ^2*t*G*H := by
    unfold M
    linarith only [congrArg (fun x => t*δ*H*x) hx]
  have h₁ : M ∣ s*t*(δ*(X*H+1))+M*(δ^2*H) :=
    dvd_add (dvd_mul_of_dvd_right hv _) (dvd_mul_right ..)
  have h₂ : M ∣ M*(δ*t*F*H+δ*t*G*H) := dvd_mul_right ..
  have h₃ := (Nat.ModEq.refl (δ^3*H+δ*t*s+δ*t*s*H)).add h₂.modEq_zero_nat
  rw [h,add_zero] at h₃
  have h₄ := h₁.modEq_zero_nat.add (Nat.ModEq.refl (δ^2*t*G*H))
  rw [zero_add] at h₄
  exact h₃.symm.trans h₄

end A211384Bridge
