import A211384ProngPairNormBound
import A211384GreedyClassify

/-!
# The third-power estimate in the presence of a factor of three

If 3 divides K, a rise Δ>Y at an exact pair satisfies E² Y³≤31878 Δ³.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem cubic_size {E Y Δ h : ℕ} (hh : 2≤h) (hΔ : (2*h-1)*Y≤2*Δ)
    (hE : E^2≤13448*h^3) : E^2*Y^3≤31878*Δ^3 := by
  have h₀ := Nat.mul_le_mul_right Y (show 3*h≤2*(2*h-1) by omega)
  rw [mul_assoc 2] at h₀
  have h₁ := Nat.pow_le_pow_left (show 3*h*Y≤4*Δ by omega) 3
  have h₂ := Nat.mul_le_mul_right (Y^3) hE
  nlinarith only [h₁,h₂,Nat.zero_le (Δ^3)]

theorem cubic_large {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq₀ : 32≤q) (he : p+1=2*q)
    (hu : Bad (p^2)) (ha : a (p^2)=a p^2)
    (hthree : 3∣mult 2 (q-1))
    (hlarge : a (p*(q-1))+a (p-1)<a (p*(q-1)+(q-1))) :
    let j := q-1
    let Y := a (p-1)
    let Δ := a (p*j+j)-a (p*j)
    a q^2*Y^3≤31878*Δ^3 := by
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
  have h₆ : q-1∣p-1 := by rw [hj];exact dvd_mul_left ..
  have h₇ : p-1∣p^2-1 := by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact dvd_mul_left ..
  have h₈ : 3∣a (p-1)/a (q-1) := by
    have h₉ : 0<F := by omega
    rw [hY,show a (q-1)=F from rfl,Nat.mul_div_cancel _ h₉]
    exact hthree
  obtain ⟨h₉,h₁₀⟩ := exact_options hp hq (by omega) he hu ha h₆ h₇ h₈
  change D^2=a (p+1)+1 at h₉
  rw [show a (p+1)=L*E by rw [he];exact mult_eq ..] at h₉
  have h₁₁ : (K=E+2 ∧ D=E+1) ∨ K=L+3 ∨ (K=9*E ∧ D+1=3*E) :=
    h₁₀.imp (fun h => ⟨h.1,h.2.2⟩)
      (fun h => h.imp (fun h => h.1) (fun h => ⟨h.1,h.2.2⟩))
  rw [hE] at h₉ h₁₁
  have h₁₂ := cubic_factor hF rfl h₉ hD hP (by omega) hm hUm hK
    (by omega : d*v=K*F+2) hh h₅ h₄ h₁₁ hD'
  have h₁₃ : a q^2≤13448*h^3 := by change E^2≤_;rwa [hE]
  refine cubic_size hh ?_ h₁₃
  have h₆ : 2*(m*F)≤K*F := by
    rw [←hK,mul_comm m u,←mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hUm)
  unfold Δ Y
  rw [hx,hy,hX,hY,h₄,Nat.sub_mul,one_mul,add_mul,mul_add,mul_one]
  change (2*h*(K*F)-K*F)≤2*(m*F*(K*F)+h*(K*F)-(m*F*(K*F)+m*F))
  rw [mul_assoc 2]
  omega

#print axioms cubic_large
end A211384Prong
