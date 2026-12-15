import A211384ProngGap

/-!
# An upper doubling jump in the exceptional cases

When G=H+2 with H dividing 2, write E=a(j+1)=KH and P=a(p+1)=LE.
The integer t=HL−F is positive and F+t divides t(t−1).  Thus t=1
with H=1, or t²≥F+2t and H(M(p+1)+1)≥Et.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 1800000

private theorem mod_shift {F t : ℕ} (ht : 0<t)
    (hd : F+t∣F*(F+1)) : F+t∣t*(t-1) := by
  have h₀ := dvd_mul_right (F+t) (F+1)
  rw [add_mul] at h₀
  have h₁ := (Nat.dvd_add_right hd).mp h₀
  have h₂ := dvd_mul_left (F+t) t
  rw [show F+t=F+1+(t-1) by omega,mul_add] at h₂
  rw [show F+1+(t-1)=F+t by omega] at h₂
  exact (Nat.dvd_add_right h₁).mp h₂

theorem exception {p j : ℕ} (hp : p.Prime) (hj₀ : 25≤j)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hne : mult 2 (p*j)≠mult 2 (p*j+j))
    (hs : scale p*(a (p*j+j)-a (p*j))≤2*a j^2)
    (hs' : a (p*j+j)-a (p*j)≤a (p-1))
    (hg : a (j+1)-a j=scale p+2) (hh : scale p∣2) :
    let K := mult 2 j
    let L := mult 2 (j+1)
    let F := a j
    let E := a (j+1)
    let H := scale p
    E=K*H ∧ H∣F ∧ E∣a (p-1) ∧
      ∃ t, 0<t ∧ H*L=F+t ∧ F+t∣t*(t-1) ∧ H∣t ∧
        H*(a (p+1)-a (p-1))=E*t ∧ E*t≤H*(M (p+1)+1) ∧
        ((t=1 ∧ H=1 ∧ L=F+1) ∨ F+2*t≤t^2) := by
  intro K L F E H
  have hp₀ : 3≤p := by omega
  obtain ⟨_,hy,_,_,h₀⟩ := bracket hp hp₀ hu hj hw hne hs hs'
  have h₁ := increasing (show j<j+1 by omega)
  have h₂ : E=K*H := by unfold K E H;omega
  have h₃ : H∣F := by
    have h : H∣F+H+2 := by rw [←h₀];exact dvd_mul_left ..
    rw [add_assoc] at h
    exact (Nat.dvd_add_left (dvd_add dvd_rfl hh)).mp h
  have h₄ : a (p-1)=K*F := by rw [hj];exact mult_eq ..
  have h₅ : a (p+1)=L*E := by rw [show p+1=2*(j+1) by omega];exact mult_eq ..
  have h₆ : E∣a (p-1) := by rw [h₂,h₄];exact mul_dvd_mul dvd_rfl h₃
  have h₇ := term_dvd (show p+1∣p*j+j from ⟨j,by ring⟩)
  rw [hy,h₅,h₄,h₂] at h₇
  have hk : 0<K := lt_of_lt_of_le (by decide) (mult_lower (by omega) 2)
  have h₈ : H*L∣F*(F+1) := by
    apply Nat.dvd_of_mul_dvd_mul_left hk
    rw [show K*(H*L)=L*(K*H) by ring,←mul_assoc K F]
    exact h₇
  have h₉ : F<H*L := by
    have h := increasing (show p-1<p+1 by omega)
    rw [h₄,h₅,h₂,show L*(K*H)=K*(H*L) by ring] at h
    exact Nat.lt_of_mul_lt_mul_left h
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h₉.le
  have ht₀ : 0<t := by omega
  rw [ht] at h₈
  have h₁₀ := mod_shift ht₀ h₈
  have h₁₁ : H∣t := (Nat.dvd_add_right h₃).mp (by rw [←ht];exact dvd_mul_right ..)
  have h₁₂ : H*(a (p+1)-a (p-1))=E*t := by
    rw [Nat.mul_sub,h₄,h₅,mul_comm L,mul_left_comm H E,
      show H*(K*F)=E*F by rw [h₂];ring,ht,mul_add,Nat.add_sub_cancel_left]
  have h₁₃ : E*t≤H*(M (p+1)+1) := by
    rw [←h₁₂]
    apply Nat.mul_le_mul_left
    have h := greedy (p+1) (by omega)
    rw [Nat.add_sub_cancel] at h
    have := OMA.A211384.prime_increment p hp₀ hp
    omega
  refine ⟨h₂,h₃,h₆,t,ht₀,ht,h₁₀,h₁₁,h₁₂,h₁₃,?_⟩
  by_cases h : t=1
  · rw [h] at h₁₁
    have h' := Nat.eq_one_of_dvd_one h₁₁
    rw [h',one_mul] at ht
    exact .inl ⟨h,h',by omega⟩
  have h₁₄ := Nat.le_of_dvd (Nat.mul_pos ht₀ (show 0<t-1 by omega)) h₁₀
  rw [Nat.mul_sub,mul_one,←sq] at h₁₄
  exact .inr (by omega)

#print axioms exception
end A211384Prong
