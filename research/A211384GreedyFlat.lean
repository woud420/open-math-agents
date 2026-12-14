import A211384GreedySlope

/-!
# When two successive products have the same quotient
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem no_flat {d q k : ℕ} (hk : 2≤k) (hd : 3≤d)
    (he : k*d-1=(k-1)*q) (hu : Bad (k*d)) :
    let Y := a (d-1)
    let R := a (q-1)
    let G := a d-Y
    let D := a q-R
    let L := mult k (d-1)
    let U := mult (k-1) (q-1)
    R*G=Y*D → a d+k≤L*G ∨ a q+U*D+1≤window k d := by
  intro Y R G D L U h
  by_contra! hn
  have h₀ := (factor_indices hk (by omega) he).2.1
  have h₁ : L*Y=U*R := by
    rw [←show a (left k d)=L*Y from mult_eq ..,h₀];exact mult_eq ..
  have h₂ : L*G=U*D := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ (by omega : 0<d-1))
    change L*G*Y=U*D*Y
    rw [mul_right_comm L,mul_right_comm U,h₁,mul_assoc,mul_assoc U,h]
  obtain ⟨h₃,_,h₄,h₅,h₆,h₇,h₈,h₉⟩ := shared_terms hk hd he hu
  let K := mult k d
  let V := mult (k-1) q
  change L*a d+_=K*a d+L*G at h₆
  change U*a q+_=V*a q+U*D+1 at h₇
  have h₁₀ : L≤K := by
    by_contra! h'
    have h₁₁ : L*G=(a (k*d)-a (left k d))+(L-K)*a d := h₈ h'.le
    have := Nat.le_mul_of_pos_left (a d) (show 0<L-K by omega)
    omega
  have h₁₁ : V≤U := by
    by_contra! h'
    exact hn.2.not_ge ((h₉ h').trans h₅)
  have h₁₂ := Nat.mul_le_mul_right (a q) h₁₁
  have h₁₃ := Nat.mul_le_mul_right (a d) h₁₀
  have h₁₄ := hd.trans (increasing.id_le d)
  have h₁₅ := h₁₄.trans (increasing (factor_indices hk (by omega) he).1).le
  have h₁₆ : L=K := by
    by_contra! h'
    have := Nat.mul_le_mul_right (a d) (show L+1≤K by omega)
    rw [add_mul,one_mul] at this
    omega
  have h₁₇ : V=U := by
    by_contra! h'
    have := Nat.mul_le_mul_right (a q) (show V+1≤U by omega)
    rw [add_mul,one_mul] at this
    omega
  rw [h₁₆] at h₆
  rw [h₁₇] at h₇
  rw [h₁₆] at h₂
  omega

#print axioms no_flat
end A211384Greedy
