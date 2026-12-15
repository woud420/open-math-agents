import A211384ProngPairZero

/-!
# Quantified separation of the two half rises at an exact pair

For a rise Δ>Y, there is an integer h≥2 such that
E≤41h² and Δ≥(h−1/2)Y. Hence E Y²≤73 Δ².
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem quad_beta {F K m d u v L D : ℕ} (hf : 32≤F)
    (hm : 0< m) (hu : 2≤u)
    (hk : m*u=K) (hd : d*v=K*F+2)
    (hf' : 3∣F) (hl : 3∣L)
    (hd₀ : 2≤D) (hd₁ : D≤3*(F+1))
    (hE : L*(F+1)=K*F+1+D)
    (ht : L*(F+1)∣D^2-1)
    (hP : L*(F+1)∣d*(K*F))
    (hb : K*F≤9*(F+1)^2)
    (hlarge : m*F*(K*F+1)+K*F<d*(K*F)) :
    ∃ h, 2≤h ∧ d=m*F+h ∧ F+1≤41*h^2 := by
  have he : F+1∣K*d := by
    apply drop_pred
    rw [mul_comm K d,mul_assoc]
    exact dvd_trans (dvd_mul_left ..) hP
  have h₀ : m*F+1<d := by
    by_contra! h
    have := Nat.mul_le_mul_right (K*F) h
    rw [add_mul,one_mul] at this
    rw [mul_add,mul_one] at hlarge
    omega
  let h := d-m*F
  have h₁ : 2≤h := by unfold h;omega
  have h₂ : d=m*F+h := by unfold h;omega
  refine ⟨h,h₁,h₂,?_⟩
  by_contra! hgt
  have h₃ : 20*h≤F := by
    have := Nat.le_self_pow (by decide : (2:ℕ)≠0) h
    omega
  have h₄ : v<u := by
    by_contra! h'
    have h₅ := Nat.mul_le_mul (show m*F+2≤d by omega) h'
    rw [add_mul,mul_right_comm m F u,hk,hd] at h₅
    omega
  let z := u-v
  have h₅ : h*K=z*m^2*F+z*m*h+2*m := by
    rw [←hk] at hd ⊢
    rw [h₂] at hd
    have h₆ : u=v+z := by unfold z;omega
    rw [h₆] at hd ⊢
    have h₇ := congrArg (fun t => m*t) hd
    nlinarith only [h₇]
  have ha : z*m^2≤9*h := by
    by_contra! hn
    have i₀ := Nat.mul_le_mul_right (F^2) (show 9*h+1≤z*m^2 by omega)
    have i₁ := Nat.mul_le_mul_right F (show z*m^2*F≤h*K by omega)
    have i₂ := Nat.mul_le_mul_left h hb
    have i₃ := Nat.mul_le_mul_right F h₃
    nlinarith only [i₀,i₁,i₂,i₃,h₃,hf,Nat.mul_le_mul_right h hf, h₁]
  have hz : 0<z := Nat.sub_pos_of_lt h₄
  have hm' : m≤3*h := by
    have i₀ := (Nat.le_mul_of_pos_left (m^2) hz).trans ha
    by_contra! hn
    have i₁ := Nat.pow_le_pow_left hn.le 2
    nlinarith only [i₀,i₁,h₁,Nat.mul_le_mul_left h h₁]
  have i₀ : m^2*F≤h*K := (Nat.mul_le_mul_right F
    (Nat.le_mul_of_pos_left (m^2) hz)).trans (by omega)
  rw [h₂] at hP he
  have i₁ : L*(F+1)=K*F+(D+1) := by omega
  have hcase : h=m ∨ z*h+2=z*m := by
    rcases either_zero h₁ hf rfl i₁ (by omega) (by omega) hm hm' i₀ he hP hgt with hx|hx
    · exact .inl hx
    exact zero_case h₁ hf rfl i₁ (by omega) hm hm' h₅ he hx hgt
  rw [←h₂] at hP
  rcases beta_linear h₁ hm hz h₅ ha hcase with ⟨α,hα,hA⟩ | h8 | h9 | h25
  · have := (pair_unique (α:=α) (by omega) hf hf' hl hd₀ hd₁ hE ht (.inl hA)).2.1 hA
    omega
  · have := (pair_unique (α:=8) (by omega) hf hf' hl hd₀ hd₁ hE ht
      (.inr ⟨h8,.inl rfl⟩)).2.2 h8
    omega
  · have := (pair_unique (α:=9) (by omega) hf hf' hl hd₀ hd₁ hE ht
      (.inr ⟨h9,.inr rfl⟩)).1
    exact no_nine h₁ hz h₃ ha h9 this h₂ hP
  exact no_twenty_five hf hd₀ hd₁ hE ht h25

theorem quad_large {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq₀ : 32≤q) (he : p+1=2*q)
    (hu : Bad (p^2)) (ha : a (p^2)=a p^2)
    (hlarge : a (p*(q-1))+a (p-1)<a (p*(q-1)+(q-1))) :
    let j := q-1
    let Y := a (p-1)
    let Δ := a (p*j+j)-a (p*j)
    ∃ h, 2≤h ∧ (2*h-1)*Y≤2*Δ ∧ a q≤41*h^2 := by
  intro j Y Δ
  have hj : p-1=2*j := by unfold j;omega
  let K := mult 2 j
  let F := a j
  let E := a q
  let L := mult 2 q
  let D := a (p+1)-a p
  have hF : 32≤F := by
    have h₀ : 32≤q-1 := by
      have h₁ := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
      omega
    exact h₀.trans (increasing.id_le _)
  have hE : E=F+1 := OMA.A211384.prime_increment q (by omega) hq
  have hX := OMA.A211384.prime_increment p (by omega) hp
  have hY : a (p-1)=K*F := by rw [hj];exact mult_eq ..
  obtain ⟨m,d,hm,_,hx,hy,hK,hd,_,hUm⟩ :=
    endpoint_factors hp (by omega) hj hu ha hY
  let u := mult 2 (p*j)
  let v := mult 2 (p*j+j)
  change m*u=K at hK
  change d*v=a p+1 at hd
  change 2≤u at hUm
  obtain ⟨h₀,_,hl,hD,hD',_,_,h₁,h₂,_⟩ := square_data hp hq (by omega) he hu ha
  change 2≤D at hD
  change D≤3*E at hD'
  change L*E+K=K*E+1+D at h₁
  change L*E∣D^2-1 at h₂
  change E%3=1 at h₀
  change 3∣L at hl
  rw [hE] at hD' h₁ h₂
  rw [mul_add K,mul_one] at h₁
  have hb : K*F≤9*(F+1)^2 := by
    have h₄ := Nat.le_of_dvd (show 0<D^2-1 by have := Nat.pow_le_pow_left hD 2;omega) h₂
    have h₅ := Nat.pow_le_pow_left hD' 2
    rw [mul_pow] at h₅
    omega
  change a (p*j)+a (p-1)<a (p*j+j) at hlarge
  rw [hx,hy,hX,hY] at hlarge
  rw [hX,hY] at hd
  have hP := term_dvd (show p+1∣p*j+j from ⟨j,by ring⟩)
  rw [hy,hY,show a (p+1)=L*E by rw [he];exact mult_eq ..,hE] at hP
  obtain ⟨h,hh,h₄,h₅⟩ := quad_beta hF hm hUm hK (by omega : d*v=K*F+2)
    (by omega) hl hD hD' (by omega) h₂ hP hb hlarge
  refine ⟨h,hh,?_,hE.trans_le h₅⟩
  have h₆ : 2*(m*F)≤K*F := by
    rw [←hK,mul_comm m u,←mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hUm)
  unfold Δ Y
  rw [hx,hy,hX,hY,h₄,Nat.sub_mul,one_mul,add_mul,mul_add,mul_one]
  change (2*h*(K*F)-K*F)≤2*(m*F*(K*F)+h*(K*F)-(m*F*(K*F)+m*F))
  rw [mul_assoc 2]
  omega

#print axioms quad_beta
#print axioms quad_large
end A211384Prong
