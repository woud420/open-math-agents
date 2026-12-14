import A211384GreedyCoprimeGaps

/-!
# An exact identity for the two earlier increments
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem gap_identity {Y R L U G D : ℕ} (_hy : 0<Y) (_hr : 0<R)
    (h : L*Y=U*R) (hc : L.gcd U=1)
    (he : L*G=U*D+1) : R*G=Y*D+Y.gcd R ∧
    Y=U*Y.gcd R ∧ R=L*Y.gcd R := by
  have h₂ : L*Y.gcd R=R := by
    rw [←Nat.gcd_mul_left,h,mul_comm L R,mul_comm U R,Nat.gcd_mul_left,
      Nat.gcd_comm U L,hc,mul_one]
  have h₃ : U*Y.gcd R=Y := by
    rw [←Nat.gcd_mul_left,←h,mul_comm L Y,mul_comm U Y,Nat.gcd_mul_left,
      Nat.gcd_comm U L,hc,mul_one]
  refine ⟨?_,h₃.symm,h₂.symm⟩
  calc
    R*G = (L*G)*Y.gcd R := by rw [mul_right_comm,h₂]
    _ = _ := by rw [he,add_mul,one_mul,mul_right_comm U,h₃]

theorem gap_difference {d q k : ℕ} (hk : 2≤k) (hd : 3≤d)
    (he : k*d-1=(k-1)*q) (hu : Bad (k*d)) :
    let Y := a (d-1)
    let R := a (q-1)
    let G := a d-Y
    let D := a q-R
    let L := mult k (d-1)
    let U := mult (k-1) (q-1)
    window k d≤a d → L*G<a d+k → U*D<a q+k-1 →
    R*G=Y*D+Y.gcd R ∧ Y=U*Y.gcd R ∧ R=L*Y.gcd R ∧
      a d*R=a q*Y+Y.gcd R ∧
      (D≤G → G=1 ∧ D=1) := by
  intro Y R G D L U hw hg hD
  obtain ⟨h₀,h₁,_⟩ := factor_indices hk (by omega) he
  obtain ⟨_,_,h₂,h₃,_⟩ := stable_quotients hk hd he hu hw hg hD
  have h₄ : L*Y=U*R := by
    rw [←show a (left k d)=L*Y from mult_eq ..,h₁];exact mult_eq ..
  have hy : 0<Y := pos _ (by omega)
  have hr : 0<R := pos _ (by omega)
  obtain ⟨h₅,h₆,h₇⟩ := gap_identity hy hr h₄ h₃ h₂
  have h₈ : a d=Y+G := (Nat.add_sub_of_le (increasing (show d-1<d by omega)).le).symm
  have h₉ : a q=R+D := (Nat.add_sub_of_le (increasing (show q-1<q by omega)).le).symm
  refine ⟨h₅,h₆,h₇,?_,?_⟩
  · rw [h₈,h₉];nlinarith only [h₅]
  intro h
  have h₁₀ : 1≤D := Nat.sub_pos_of_lt (increasing (by omega : q-1<q))
  have h₁₁ := (shared_terms hk hd he hu).1
  have h₁₂ : U<L := h₁₁
  have h₁₃ := Nat.mul_le_mul (show U+1≤L by omega) (show D≤G from h)
  change L*G=U*D+1 at h₂
  rw [add_mul,one_mul] at h₁₃
  have h₁₄ := Nat.mul_le_mul_right G (show U+1≤L by omega)
  rw [add_mul,one_mul] at h₁₄
  have := Nat.mul_le_mul_left U h
  omega

#print axioms gap_difference
end A211384Greedy
