import A211384GreedyRisePair

/-!
# A square-root improvement to the lower bound for an inverse
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem inverse_root {X Y g l w : ℕ} (hx : X=Y+1) (hg : 1<g) (hgy : g<Y)
    (hl : 0<l) (hw : 0<w) (he : g*w ≡ 1 [MOD Y*(X*l+g)]) :
    ∃ e, w=Y+X*l+e ∧ Y-g<e ∧ Y≤e^2 := by
  let B := Y*(X*l+g)
  let s := Y-g
  have hs : Y=g+s := (Nat.add_sub_of_le hgy.le).symm
  have hs₀ : 0<s := Nat.sub_pos_of_lt hgy
  have h₀ : 1<g*w := hg.trans_le (Nat.le_mul_of_pos_right g hw)
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' h₀.le).mp he.symm
  change g*w-1=B*t at ht
  have ht₀ : 0<t := Nat.pos_of_mul_pos_left (show 0<B*t by omega)
  have h₁ := Nat.le_mul_of_pos_right B ht₀
  have h₂ : B=g*(Y+X*l)+s*(X*l) := by unfold B;rw [hs];ring
  have h₃ : Y+X*l<w := Nat.lt_of_mul_lt_mul_left
    (by omega : g*(Y+X*l)<g*w)
  let e := w-(Y+X*l)
  have he₀ : w=Y+X*l+e := (Nat.add_sub_of_le h₃.le).symm
  have h₄ : g*w=g*(Y+X*l)+g*e := by rw [←mul_add,←he₀]
  have h₅ := Nat.le_mul_of_pos_right X hl
  have h₆ : s<e := Nat.lt_of_mul_lt_mul_left (show g*s<g*e by
    have := Nat.mul_le_mul_left s (show g≤X*l by omega)
    rw [mul_comm g s]
    omega)
  refine ⟨e,he₀,h₆,?_⟩
  by_cases ht' : t=1
  · rw [ht',mul_one] at ht
    have h₇ : g*e=1+s*(X*l) := by omega
    have h₈ : X∣(s+1)*e+1 := by
      have ht : (s+1)*e+1+X*(s*l)=X*e := by
        have hx' : X=g+(s+1) := by omega
        calc
          _ = (s+1)*e+(1+s*(X*l)) := by ring
          _ = X*e := by rw [←h₇,←add_mul,add_comm,hx']
      exact (Nat.dvd_add_left (dvd_mul_right X _)).mp (by rw [ht];exact dvd_mul_right ..)
    have h₉ := Nat.le_of_dvd (by omega : 0<(s+1)*e+1) h₈
    rw [sq]
    have := Nat.mul_le_mul_right e (show s+1≤e by omega)
    omega
  have h₇ := Nat.mul_le_mul_left B (show 2≤t by omega)
  have h₈ : g*Y≤B := by unfold B;rw [mul_comm g Y];exact Nat.mul_le_mul_left _ (by omega)
  have h₉ : Y<e := Nat.lt_of_mul_lt_mul_left (by omega : g*Y<g*e)
  rw [sq]
  exact h₉.le.trans (Nat.le_mul_of_pos_right _ (by omega))

#print axioms inverse_root
end A211384Greedy
