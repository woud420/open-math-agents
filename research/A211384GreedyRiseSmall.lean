import A211384GreedyRiseTail

/-!
# The multiplier in the small residual range
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem small_residual {X Y g l w e : ℕ} (hx : X=Y+1) (hg : 1<g) (hgy : g<Y)
    (hl : 0<l) (he : g*w ≡ 1 [MOD Y*(X*l+g)])
    (hw : w=Y+X*l+e) (hs : Y-g<e) (ht : w<Y+X+Y) :
    l=1 ∧ ∃ j, 0<j ∧ e=Y-g+j ∧ (Y-g+1)*e+1=X*j ∧ X*j≤e^2+1 := by
  have h₀ := Nat.le_mul_of_pos_right X hl
  have h₁ : l=1 := by
    by_contra! h
    have := Nat.mul_le_mul_left X (show 2≤l by omega)
    omega
  subst l
  rw [mul_one] at hw he
  let s := Y-g
  have hs₀ : Y=g+s := (Nat.add_sub_of_le hgy.le).symm
  have h₂ : 1<g*w := hg.trans_le (Nat.le_mul_of_pos_right g (by omega))
  obtain ⟨t,ht'⟩ := (Nat.modEq_iff_dvd' h₂.le).mp he.symm
  have ht₀ := Nat.pos_of_mul_pos_left (show 0<Y*(X+g)*t by omega)
  have h₃ : Y*(X+g)=g*(Y+X)+s*X := by rw [hs₀];ring
  have h₄ : g*w=g*(Y+X)+g*e := by rw [←mul_add,←hw]
  have h₅ : t=1 := by
    by_contra! h
    have h₆ := Nat.mul_le_mul_left (Y*(X+g)) (show 2≤t by omega)
    have h₇ := Nat.mul_le_mul_left g (show e≤Y+X by omega)
    omega
  rw [h₅,mul_one] at ht'
  have h₆ : g*e=s*X+1 := by omega
  let j := e-s
  have hj : 0<j := Nat.sub_pos_of_lt hs
  have hj' : e=s+j := (Nat.add_sub_of_le (show s≤e by unfold s;omega)).symm
  have h₇ : (s+1)*e+1=X*j := by
    have h₈ : (s+1)*e+1+s*X=X*j+s*X := by
      calc
        _ = (s+1)*e+(s*X+1) := by ring
        _ = X*e := by rw [←h₆,←add_mul,show s+1+g=X by omega]
        _ = _ := by rw [hj'];ring
    exact Nat.add_right_cancel h₈
  refine ⟨rfl,j,hj,hj',h₇,?_⟩
  rw [←h₇,sq]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right e (by omega)) 1

#print axioms small_residual
end A211384Greedy
