import A211384ProngBracket

/-!
# A cubic bound for the jump at the upper half-index

Write E=a(j+1)=F+G.  Under the nonconstant small-rise alternative,
E divides KF(F+1) and KH=F+H+2.  Consequently E divides KG(G−1).
If G=H+2 then H divides 2, otherwise E divides G(G−1)|G−H−2|.
This strengthens descent to the composite half-index by removing any
coprimality assumption on its term.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 1800000

private theorem cubic {K F G H : ℕ} (hF : 25≤F) (hG : 2≤G) (hH : 0<H)
    (h : K*H=F+H+2) (hd : F+G∣K*F*(F+1)) :
    F+G∣K*G*(G-1) ∧ 3≤G ∧
      ((G=H+2 ∧ H∣2) ∨ F+G≤G*(G-1)*((G-(H+2))+(H+2-G))) := by
  have h₀ : F+G∣K*G*(G-1) := by
    have h₁ := dvd_mul_left (F+G) (K*(F+1))
    have h₂ := dvd_mul_left (F+G) (K*G)
    rw [show K*(F+1)*(F+G)=K*F*(F+1)+K*G*(F+1) by ring] at h₁
    have h₃ := (Nat.dvd_add_right hd).mp h₁
    rw [show F+G=F+1+(G-1) by omega,mul_add] at h₂
    rw [show F+1+(G-1)=F+G by omega] at h₂
    exact (Nat.dvd_add_right h₃).mp h₂
  have h₁ : 3≤G := by
    by_contra! hh
    rw [show G=2 by omega,show 2-1=1 by decide,mul_one] at h₀
    have h₂ : 0<K := Nat.pos_of_mul_pos_right (show 0<K*H by omega)
    have h₃ := Nat.le_of_dvd (show 0<K*2 by omega) h₀
    have h₄ : H≤2 := by
      by_contra! ht
      have h₅ := Nat.mul_le_mul_left (K-1) (show 3≤H by omega)
      rw [Nat.sub_mul K 1 3,Nat.sub_mul K 1 H,one_mul,one_mul] at h₅
      omega
    interval_cases H
    · rw [mul_one] at h
      have h₅ := Nat.dvd_sub h₀ (dvd_mul_right (F+2) 2)
      rw [show K*2-(F+2)*2=2 by omega] at h₅
      have := Nat.le_of_dvd (by decide : 0<2) h₅
      omega
    have h₅ := Nat.dvd_sub h₀ (dvd_mul_right (F+2) 1)
    rw [show K*2-(F+2)*1=2 by omega] at h₅
    have := Nat.le_of_dvd (by decide : 0<2) h₅
    omega
  refine ⟨h₀,h₁,?_⟩
  by_cases h₂ : G=H+2
  · left
    refine ⟨h₂,?_⟩
    rw [show F+G=K*H by omega,mul_assoc] at hd
    have hk : 0<K := Nat.pos_of_mul_pos_right (show 0<K*H by omega)
    have h₃ := Nat.dvd_of_mul_dvd_mul_left hk hd
    have h₄ : H∣F+2 := by
      have h' := dvd_mul_left H K
      rw [h,show F+H+2=F+2+H by omega] at h'
      exact (Nat.dvd_add_left dvd_rfl).mp h'
    have h₅ := Nat.dvd_sub (dvd_mul_of_dvd_left h₄ (F+1)) h₃
    rw [show (F+2)*(F+1)-F*(F+1)=2*(F+1) by rw [add_mul,Nat.add_sub_cancel_left]] at h₅
    have h₆ := Nat.dvd_sub (dvd_mul_of_dvd_right h₄ 2) h₅
    rwa [show 2*(F+2)-2*(F+1)=2 by omega] at h₆
  right
  have h₃ : F+G∣G*(G-1)*(F+H+2) := by
    rw [←h,show G*(G-1)*(K*H)=K*G*(G-1)*H by ring]
    exact dvd_mul_of_dvd_left h₀ H
  have h₄ := dvd_mul_left (F+G) (G*(G-1))
  have h₅ := dvd_add (Nat.dvd_sub h₄ h₃) (Nat.dvd_sub h₃ h₄)
  rw [←Nat.mul_sub,←Nat.mul_sub,←mul_add,
    show F+G-(F+H+2)=G-(H+2) by omega,show F+H+2-(F+G)=H+2-G by omega] at h₅
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) h₅

theorem upper_gap {p j : ℕ} (hp : p.Prime) (hj₀ : 25≤j)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hne : mult 2 (p*j)≠mult 2 (p*j+j))
    (hs : scale p*(a (p*j+j)-a (p*j))≤2*a j^2)
    (hs' : a (p*j+j)-a (p*j)≤a (p-1))
    (hq : ¬(j+1).Prime) :
    let K := mult 2 j
    let F := a j
    let E := a (j+1)
    let G := E-F
    let H := scale p
    (Bad (j+1) ∧ Earlier (p^2)) ∨
      (E∣K*G*(G-1) ∧ 3≤G ∧
       ((G=H+2 ∧ H∣2) ∨ E≤G*(G-1)*((G-(H+2))+(H+2-G)))) := by
  intro K F E G H
  have h₀ := hj₀.trans (increasing.id_le j)
  have h₁ := increasing (show j<j+1 by omega)
  have h₂ : F+G=E := Nat.add_sub_of_le h₁.le
  have h₃ : 0<G := Nat.sub_pos_of_lt h₁
  by_cases h : G=1
  · have h₄ : Bad (j+1) := ⟨by omega,hq,by omega,by omega,by
      rw [Nat.add_sub_cancel]
      exact (h₂.symm.trans (by rw [h]))⟩
    exact .inl ⟨h₄,j+1,lt_of_lt_of_le (by omega : j+1<p) (Nat.le_self_pow (by decide) _),h₄⟩
  have hp₀ : 3≤p := by omega
  obtain ⟨_,hy,_,_,h₄⟩ := bracket hp hp₀ hu hj hw hne hs hs'
  have h₅ := term_dvd (show j+1∣p*j+j by rw [←(half_indices hp₀ hj).2.2];exact dvd_mul_right ..)
  have h₆ : a (p-1)=K*F := by rw [hj];exact mult_eq ..
  rw [hy,h₆] at h₅
  have h₇ := cubic h₀ (show 2≤G by omega) (scale_eq hp hp₀ hu).1 h₄ (by rw [h₂];exact h₅)
  rw [h₂] at h₇
  exact .inr h₇

#print axioms upper_gap
end A211384Prong
