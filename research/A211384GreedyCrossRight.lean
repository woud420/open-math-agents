import A211384GreedyCrossPair

/-!
# The same divisor pair past the unit step
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem pair_right {d e n i : ℕ} (hd : 0<d)
    (hl : n < i) (ha : d∣n) (hb : e∣n-1) (hc : d∣ i) (hf : e∣ i)
    (hu : Bad n) :
    let X := a d
    let Y := a e
    let T := a i-a n
    ∃ u v, 0<u ∧ 0<v ∧ T=u*X ∧ T+1=v*Y ∧
      (e<d → u<v ∧ (X-Y)*v+1=X*(v-u) ∧ Y*(X-1)≤(X-Y)*(T+1)) ∧
      (d<e → (e=d+1 ∧ u=1 ∧ v=1 ∧ Y=X+1) ∨
        (v<u ∧ (Y-X)*v=X*(u-v)+1 ∧ Y*(X+1)≤(Y-X)*(T+1))) := by
  intro X Y T
  have h₀ := increasing hl
  have h₁ := hu.2.2.2.2
  obtain ⟨u,hu'⟩ := Nat.dvd_sub (term_dvd hc) (term_dvd ha)
  obtain ⟨v,hv⟩ := Nat.dvd_sub (term_dvd hf) (term_dvd hb)
  rw [mul_comm] at hu' hv
  change T=u*X at hu'
  change a i-a (n-1)=v*Y at hv
  have h₂ : T+1=v*Y := by unfold T;omega
  have h₃ : 0<v := Nat.pos_of_mul_pos_right (show 0<v*Y by omega)
  have h₄ : 0<u := Nat.pos_of_mul_pos_right (show 0<u*X by unfold T at *;omega)
  refine ⟨u,v,h₄,h₃,hu',h₂,?_,?_⟩
  · intro h
    have h₅ : Y<X := increasing h
    have h₆ : u<v := Nat.lt_of_mul_lt_mul_right
      ((Nat.mul_le_mul_left u h₅.le).trans_lt (by omega : u*X<v*Y))
    have h₇ : (X-Y)*v+1=X*(v-u) := by
      rw [Nat.sub_mul,Nat.mul_sub,mul_comm Y v,mul_comm X u]
      have := Nat.mul_le_mul_right v h₅.le
      rw [mul_comm Y v] at this
      omega
    have h₈ := Nat.le_mul_of_pos_right X (Nat.sub_pos_of_lt h₆)
    exact ⟨h₆,h₇,by rw [h₂,←mul_assoc,mul_comm _ Y];exact Nat.mul_le_mul_left _ (by omega)⟩
  intro h
  have h₅ : X<Y := increasing h
  have h₆ : v≤u := by
    by_contra! h'
    have h₇ := Nat.mul_le_mul_right Y (show u+1≤v by omega)
    rw [add_mul,one_mul] at h₇
    have h₈ := Nat.mul_lt_mul_of_pos_left h₅ h₄
    have := pos d hd
    unfold X at *
    omega
  have h₇ : (Y-X)*v=X*(u-v)+1 := by
    rw [Nat.sub_mul,Nat.mul_sub,mul_comm Y v,mul_comm X u]
    have := Nat.mul_le_mul_right X h₆
    rw [mul_comm v X,mul_comm u X] at this
    rw [mul_comm u X] at hu' ⊢
    omega
  rcases h₆.eq_or_lt with h'|h'
  · rw [h',Nat.sub_self,mul_zero,zero_add] at h₇
    have h₈ := Nat.eq_one_of_dvd_one (show u∣1 from ⟨Y-X,(by rw [mul_comm];exact h₇.symm)⟩)
    rw [h₈,mul_one] at h₇
    have h₉ : e=d+1 := by
      by_contra! hn
      have h₁₀ := increasing (show d<d+1 by omega)
      have h₁₁ := increasing (show d+1<e by omega)
      unfold X Y at *
      omega
    exact .inl ⟨h₉,h₈,by omega,by omega⟩
  have h₈ := Nat.le_mul_of_pos_right X (Nat.sub_pos_of_lt h')
  exact .inr ⟨h',h₇,by rw [h₂,←mul_assoc,mul_comm _ Y];exact Nat.mul_le_mul_left _ (by omega)⟩

#print axioms pair_right
end A211384Greedy
