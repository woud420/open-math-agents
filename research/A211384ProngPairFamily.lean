import A211384ProngPairConclusion

/-!
# Sharpness at the level of endpoint equations

These are numerical solutions of the necessary conditions only. They are
not asserted to occur in the greedy sequence. The half rise satisfies
Y<Δ and Δ²≤3EY² for arbitrarily large E. Thus the exponent of E in
the large branch of pair_conclusion cannot be improved using just this
system of endpoint equations.
-/

namespace A211384Prong
set_option maxHeartbeats 2000000

theorem pair_family (n : ℕ) :
    let h := 24*n+23
    let F := 288*n^2+540*n+252
    let E := F+1
    let K := E+2*h
    let L := K+1
    let d := F+h
    let D := 2*d+1
    let X := K*F+1
    let Y := K*F
    let x := F*X
    let y := d*Y
    let u := K
    let v := F+24*n+22
    let Δ := y-x
    n<E ∧ h^2=2*E+h ∧ 12∣F ∧ E%3=1 ∧ E%2=1 ∧ 3∣L ∧ ¬3∣K ∧
    2≤D ∧ D≤3*E ∧ 3∣D+1 ∧ L*E=X+D ∧ D^2=4*(L*E)+1 ∧
    2≤v ∧ v<u ∧ u*x=Y*X ∧ d*v=X+1 ∧ v*y=Y*(X+1) ∧
    L*E∣y ∧ Y<Δ ∧ Δ^2≤3*E*Y^2 := by
  intro h F E K L d D X Y x y u v Δ
  have h₁₇ : E%3=1 := by unfold E F;omega
  have h₁₈ : E%2=1 := by unfold E F;omega
  have h₁₉ : 3∣L := by unfold L K E F h;omega
  have h₂₀ : ¬3∣K := by unfold K E F h;omega
  have h₂₁ : 2≤D := by unfold D d h;omega
  have h₂₂ : D≤3*E := by unfold D d E h F;omega
  have h₂₃ : 3∣D+1 := by unfold D d F h;omega
  have h₂₄ : 2≤v := by unfold v;omega
  have h₂₅ : v<u := by unfold u v K E h;omega
  have h₁ : F=12*(24*n^2+45*n+21) := by unfold F;ring
  have h₂ : h^2=2*E+h := by unfold h E F;ring
  have h₃ : n<E := by unfold E F;omega
  have h₄ : 12∣F := ⟨_,h₁⟩
  have h₅ : h≤E := by unfold h E F;omega
  have h₆ : L*E=X+D := by unfold L X K D d E F h;ring
  have h₇ : D^2=4*(L*E)+1 := by unfold L K D d E F h;ring
  have h₈ : d*v=X+1 := by unfold d v X K E F h;ring
  have h₉ : L*E∣y := by
    refine ⟨F+24*n+21,?_⟩
    unfold y d Y L K E F h;ring
  have h₁₀ : 0<F := by unfold F;omega
  have h₁₁ : 2*F≤Y := by unfold Y;exact Nat.mul_le_mul_right _ (by omega)
  have h₁₂ : y=F*Y+h*Y := by unfold y d;ring
  have h₁₃ : x=F*Y+F := by unfold x X Y;ring
  have h₁₄ := Nat.mul_le_mul_right Y (show 2≤h by omega)
  have h₁₅ : Δ≤h*Y := by unfold Δ;omega
  have h₁₆ : Δ^2≤3*E*Y^2 := by
    have h₁₇ := Nat.pow_le_pow_left h₁₅ 2
    rw [mul_pow] at h₁₇
    exact h₁₇.trans (Nat.mul_le_mul_right _ (by omega))
  have h₂₆ : u*x=Y*X := by unfold u x Y;ring
  have h₂₇ : v*y=Y*(X+1) := by unfold y;rw [show v*(d*Y)=Y*(d*v) by ring,h₈]
  have h₂₈ : Y<Δ := by unfold Δ;omega
  exact ⟨h₃,h₂,h₄,h₁₇,h₁₈,h₁₉,h₂₀,h₂₁,h₂₂,h₂₃,h₆,h₇,h₂₄,h₂₅,h₂₆,h₈,h₂₇,h₉,h₂₈,h₁₆⟩

#print axioms pair_family
end A211384Prong
