import A211384GreedyRiseFilter

/-!
# The only small residue is a square
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem residual_square {X Y g l w e : ℕ} (hx : X=Y+1) (hg : 1<g) (hgy : g<Y)
    (hl : 0<l) (he : g*w ≡ 1 [MOD Y*(X*l+g)])
    (hw : w=Y+X*l+e) (hs : Y-g<e) (ht : w<Y+X+Y)
    (hs' : e^2+1<37*X) (hy : 3∣Y) (hb : 27∣Y*(X*l+g)) :
    l=1 ∧ Y=e^2 ∧ 9∣e ∧ g+e=Y+1 ∧ w=2*Y+1+e := by
  obtain ⟨hl',j,hj,h₀,h₁,h₂⟩ := small_residual hx hg hgy hl he hw hs ht
  have h₃ : j<37 := Nat.lt_of_mul_lt_mul_left (h₂.trans_lt (by rwa [mul_comm 37] at hs'))
  subst l
  rw [mul_one] at hb hw
  have h₄ : e^2+e+1=j*(Y+1+e) := by
    have h' : (Y-g+1)*e+1+j*e=e^2+e+1 := by
      calc
        _ = (Y-g+j)*e+e+1 := by ring
        _ = _ := by rw [←h₀,sq]
    rw [←h',h₁,hx];ring
  have h₅ : Y*(2*Y+1+j) ≡ Y*e [MOD 27] := by
    rw [show 2*Y+1+j=X+g+e by omega,mul_add]
    simpa using hb.modEq_zero_nat.add_right (Y*e)
  obtain ⟨h₆,_,h₇⟩ := small_filter hy hj h₃ h₄ h₅
  rw [h₆,one_mul] at h₄
  exact ⟨rfl,by omega,h₇,by omega,by omega⟩

theorem residual_split {X Y g l w e : ℕ} (hx : X=Y+1) (hg : 1<g) (hgy : g<Y)
    (hl : 0<l) (he : g*w ≡ 1 [MOD Y*(X*l+g)])
    (hw : w=Y+X*l+e) (hs : Y-g<e)
    (hy : 3∣Y) (hb : 27∣Y*(X*l+g)) (hy₀ : 40≤Y) :
    37*X≤(w-(Y+X))^2+1 ∨
    (l=1 ∧ Y=e^2 ∧ 9∣e ∧ g+e=Y+1 ∧ w=2*Y+1+e) := by
  by_cases h : 37*X≤(w-(Y+X))^2+1
  · exact Or.inl h
  have ht : w<Y+X+Y := by
    by_contra! hn
    have := Nat.pow_le_pow_left (show Y≤w-(Y+X) by omega) 2
    nlinarith
  have h₀ := Nat.le_mul_of_pos_right X hl
  have h₁ := Nat.pow_le_pow_left (show e≤w-(Y+X) by omega) 2
  exact Or.inr (residual_square hx hg hgy hl he hw hs ht (by omega) hy hb)

#print axioms residual_square
#print axioms residual_split
end A211384Greedy
