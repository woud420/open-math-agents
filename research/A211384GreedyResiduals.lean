import A211384GreedyTwoBounds

/-!
# The common predecessor multiplicity divides a signed linear form
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem common_factor {d q k : ℕ} (hk : 2≤k) (hd : 3≤d)
    (he : k*d-1=(k-1)*q) :
    let Y := a (d-1)
    let R := a (q-1)
    let C := a (left k d)
    let L := mult k (d-1)
    let U := mult (k-1) (q-1)
    let m := L.gcd U
    C=m*Y.lcm R ∧ m= C/Y.lcm R := by
  intro Y R C L U m
  obtain ⟨h₀,h₁,_⟩ := factor_indices hk (by omega) he
  have h₂ : C=L*Y := mult_eq ..
  have h₃ : C=U*R := by unfold C;rw [h₁];exact mult_eq ..
  have hy : 0<Y := pos _ (by omega)
  have hr : 0<R := pos _ (by omega)
  have h₄ : C=m*Y.lcm R := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left R hy)
    rw [mul_assoc,mul_comm (Y.lcm R),Nat.gcd_mul_lcm]
    unfold m
    rw [←Nat.gcd_mul_right,←Nat.gcd_mul_left]
    rw [show L*(Y*R)=C*R by rw [h₂];ring,show U*(Y*R)=C*Y by rw [h₃];ring,Nat.gcd_comm]
  exact ⟨h₄,by rw [h₄,Nat.mul_div_cancel _ (Nat.lcm_pos hy hr)]⟩

theorem common_residual {d q k : ℕ} (hk : 2≤k) (hd : 3≤d)
    (he : k*d-1=(k-1)*q) (hu : Bad (k*d)) :
    let K := mult k d
    let L := mult k (d-1)
    let U := mult (k-1) (q-1)
    let V := mult (k-1) q
    let G := a d-a (d-1)
    let D := a q-a (q-1)
    let m := L.gcd U
    (L*G≡U*D+1 [MOD m] → m=1) ∧
      ((K=L ∧ U=V) → L*G=U*D+1 ∧ m=1 ∧ G.Coprime D ∧
        a (left k d)=(a (d-1)).lcm (a (q-1))) := by
  intro K L U V G D m
  have h₀ : m∣L*G := dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _
  have h₁ : m∣U*D := dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _
  have h₂ : L*G≡U*D+1 [MOD m] → m=1 := by
    intro h
    have h' := h.symm.trans h₀.modEq_zero_nat
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right h₁).mp (Nat.modEq_zero_iff_dvd.mp h'))
  refine ⟨h₂,?_⟩
  rintro ⟨h₃,h₄⟩
  obtain ⟨_,_,_,_,h₅,h₆,_⟩ := shared_terms hk hd he hu
  change L*a d+_=K*a d+L*G at h₅
  change U*a q+_=V*a q+U*D+1 at h₆
  rw [h₃] at h₅
  rw [←h₄] at h₆
  have h₇ : L*G=U*D+1 := by omega
  have h₈ := h₂ (by rw [h₇])
  have h₉ : (L*G).Coprime (U*D) := by rw [h₇];simp
  have h₁₀ : a (left k d)=m*(a (d-1)).lcm (a (q-1)) := (common_factor hk hd he).1
  exact ⟨h₇,h₈,(h₉.of_dvd_left (dvd_mul_left ..)).of_dvd_right (dvd_mul_left ..),
    by rw [h₁₀,h₈,one_mul]⟩

#print axioms common_factor
#print axioms common_residual
end A211384Greedy
