import A211384GreedyHigher

/-!
# Two arbitrary divisors on opposite sides of a unit step
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem pair_left {d e n i : ℕ} (_hd : 0<d) (he : 0<e)
    (hl : i < n-1) (ha : d∣n) (hb : e∣n-1) (hc : d∣ i) (hf : e∣ i)
    (hu : Bad n) :
    let X := a d
    let Y := a e
    let S := a n-a i
    ∃ u v, 0<u ∧ 0<v ∧ S=u*X ∧ S=v*Y+1 ∧
      (d<e → v<u ∧ (Y-X)*u+1=Y*(u-v) ∧ X*(Y-1)≤(Y-X)*S) ∧
      (e<d → (d=e+1 ∧ u=1 ∧ v=1 ∧ X=Y+1) ∨
        (u<v ∧ (X-Y)*u=Y*(v-u)+1 ∧ X*(Y+1)≤(X-Y)*S)) := by
  intro X Y S
  have h₀ := increasing hl
  have h₁ := hu.2.2.2.2
  obtain ⟨u,hu'⟩ := Nat.dvd_sub (term_dvd ha) (term_dvd hc)
  obtain ⟨v,hv⟩ := Nat.dvd_sub (term_dvd hb) (term_dvd hf)
  rw [mul_comm] at hu' hv
  change S=u*X at hu'
  change a (n-1)-a i=v*Y at hv
  have h₂ : S=v*Y+1 := by unfold S;omega
  have h₃ : 0<v := Nat.pos_of_mul_pos_right (show 0<v*Y by omega)
  have h₄ : 0<u := Nat.pos_of_mul_pos_right (show 0<u*X by omega)
  refine ⟨u,v,h₄,h₃,hu',h₂,?_,?_⟩
  · intro h
    have h₅ : X<Y := increasing h
    have h₆ : v<u := Nat.lt_of_mul_lt_mul_right
      ((Nat.mul_le_mul_left v h₅.le).trans_lt (by omega : v*Y<u*X))
    have h₇ : (Y-X)*u+1=Y*(u-v) := by
      rw [Nat.sub_mul,Nat.mul_sub,mul_comm X u,mul_comm Y v]
      have := Nat.mul_le_mul_right u h₅.le
      rw [mul_comm X u] at this
      omega
    have h₈ := Nat.le_mul_of_pos_right Y (Nat.sub_pos_of_lt h₆)
    exact ⟨h₆,h₇,by rw [hu',←mul_assoc,mul_comm _ X];exact Nat.mul_le_mul_left _ (by omega)⟩
  intro h
  have h₅ : Y<X := increasing h
  have h₆ : u≤v := by
    by_contra! h'
    have h₇ := Nat.mul_le_mul_right X (show v+1≤u by omega)
    rw [add_mul,one_mul] at h₇
    have h₈ := Nat.mul_lt_mul_of_pos_left h₅ h₃
    have := pos e he
    unfold Y at *
    omega
  have h₇ : (X-Y)*u=Y*(v-u)+1 := by
    rw [Nat.sub_mul,Nat.mul_sub,mul_comm X u,mul_comm Y v]
    have := Nat.mul_le_mul_right Y h₆
    rw [mul_comm u Y] at this
    rw [mul_comm v Y] at this h₂ ⊢
    omega
  rcases h₆.eq_or_lt with h'|h'
  · rw [h',Nat.sub_self,mul_zero,zero_add] at h₇
    have h₈ := Nat.eq_one_of_dvd_one (show v∣1 from ⟨X-Y,(by rw [mul_comm];exact h₇.symm)⟩)
    rw [h₈,mul_one] at h₇
    have h₉ : d=e+1 := by
      by_contra! hn
      have h₁₀ := increasing (show e<e+1 by omega)
      have h₁₁ := increasing (show e+1<d by omega)
      unfold X Y at *
      omega
    exact .inl ⟨h₉,by omega,h₈,by omega⟩
  have h₈ := Nat.le_mul_of_pos_right Y (Nat.sub_pos_of_lt h')
  exact .inr ⟨h',h₇,by rw [hu',←mul_assoc,mul_comm _ X];exact Nat.mul_le_mul_left _ (by omega)⟩

#print axioms pair_left
end A211384Greedy
