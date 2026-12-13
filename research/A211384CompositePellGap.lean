import A211384CompositeCross

/-!
# A resultant at the Pell solution

If (X K + D)b = (X−1)(4X−1)², put kX=bD+1.
Then kX−1 divides D(k−1)(k−4)². In the nonexceptional cases
this bounds X by a cubic in D once K is at least 4X−3.
-/

namespace A211384Composite
set_option maxHeartbeats 2400000

variable {X Y D K k b c : ℕ}

private theorem factors_mod (hx : X=Y+1) (_hd : 0<D) (_hb : 0<b)
    (he : (X*K+D)*b=Y*(4*Y+3)^2) (hk : b*D+1=k*X) (hk' : 1≤k) :
    b∣(k-1)*(k-4)^2 ∧ b∣(k-1)*(4-k)^2 := by
  have h₀ : k*X ≡ 1 [MOD b] := by
    rw [←hk]
    exact (dvd_mul_right ..).modEq_zero_nat.add_right 1
  have h₁ : k*Y+(k-1) ≡ 0 [MOD b] := by
    rw [show k*Y+(k-1)=b*D by
      rw [hx,mul_add,mul_one] at hk
      omega]
    exact (dvd_mul_right ..).modEq_zero_nat
  have h₂ : k*(4*Y+3)+k ≡ 4 [MOD b] := by
    rw [show k*(4*Y+3)+k=4*(k*X) by rw [hx];ring]
    simpa using h₀.mul_left 4
  have h₃ : (k-1)*(k*(4*Y+3))^2 ≡ 0 [MOD b] := by
    have h₄ : k*Y*(k*(4*Y+3))^2 ≡ 0 [MOD b] := by
      rw [show k*Y*(k*(4*Y+3))^2=k^3*(Y*(4*Y+3)^2) by ring,←he]
      exact (dvd_mul_of_dvd_right (dvd_mul_left ..) _).modEq_zero_nat
    have h₅ := h₁.mul_right ((k*(4*Y+3))^2)
    rw [add_mul,zero_mul] at h₅
    have h₆ := h₄.add_right ((k-1)*(k*(4*Y+3))^2)
    rw [zero_add] at h₆
    exact h₆.symm.trans h₅
  have h₄ (z t : ℕ) (hz : z+t ≡ 0 [MOD b]) : z^2 ≡ t^2 [MOD b] := by
    have h₅ := hz.mul_right z
    have h₆ := hz.mul_right t
    rw [add_mul,mul_comm t z,zero_mul] at h₅
    rw [add_mul,zero_mul] at h₆
    rw [sq,sq]
    exact Nat.ModEq.add_left_cancel' (z*t)
      (by rw [add_comm _ (z*z)];exact h₅.trans h₆.symm)
  constructor
  · rcases le_total k 4 with h|h
    · rw [Nat.sub_eq_zero_of_le h];simp
    have hh : k*(4*Y+3)+(k-4) ≡ 0 [MOD b] := by
      apply Nat.ModEq.add_right_cancel' 4
      rw [add_assoc,Nat.sub_add_cancel h,zero_add]
      exact h₂
    exact Nat.modEq_zero_iff_dvd.mp (((h₄ _ _ hh).symm.mul_left _).trans h₃)
  rcases le_total 4 k with h|h
  · rw [Nat.sub_eq_zero_of_le h];simp
  have hh : k*(4*Y+3) ≡ 4-k [MOD b] := by
    apply Nat.ModEq.add_right_cancel' k
    rw [Nat.sub_add_cancel h]
    exact h₂
  exact Nat.modEq_zero_iff_dvd.mp (((hh.symm.pow 2).mul_left _).trans h₃)

theorem pell_gap (hx : X=Y+1) (hy : 1≤Y) (hd : 0<D) (hb : 0<b)
    (he : (X*K+D)*b=Y*(4*Y+3)^2) (hK : 4*Y+1≤K) :
    K=8*(2*Y+1)*D ∨ K+D=4*Y*D ∨ X≤16*D^3 := by
  have h₀ : X*K*b+D*b+1=X*(Y*(16*Y+8)+1) := by
    rw [add_mul] at he
    rw [he,hx]
    ring
  have h₁ : X∣b*D+1 := by
    rw [mul_comm b]
    apply (Nat.dvd_add_right (show X∣X*K*b by exact dvd_mul_of_dvd_left (dvd_mul_right ..) _)).mp
    rw [←add_assoc,h₀]
    exact dvd_mul_right ..
  obtain ⟨k,hk⟩ := h₁
  rw [mul_comm X k] at hk
  have hk' : 1≤k := Nat.pos_of_mul_pos_right (show 0<k*X by omega)
  have hb' : b<4*X := by
    by_contra! h
    have h₂ := Nat.mul_le_mul (show X*(4*Y+1)≤X*K+D by
      exact (Nat.mul_le_mul_left _ hK).trans (Nat.le_add_right ..)) h
    rw [he,hx] at h₂
    nlinarith only [h₂,hy]
  have hk₁ : k≤4*D := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<X)
    have := Nat.mul_lt_mul_of_pos_right hb' hd
    rw [←hk,mul_right_comm 4]
    omega
  by_cases h : k=1
  · left
    have h₂ : b*D=Y := by rw [h] at hk;omega
    have h₃ : X*K+D=D*(4*Y+3)^2 := by
      apply Nat.eq_of_mul_eq_mul_right hb
      rw [he,mul_right_comm,mul_comm D b,h₂]
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<X)
    rw [hx] at h₃ ⊢
    nlinarith only [h₃]
  right
  by_cases h' : k=4
  · left
    have h₂ : b*D=4*Y+3 := by rw [h'] at hk;omega
    have h₃ : X*K+D=Y*(4*Y+3)*D := by
      apply Nat.eq_of_mul_eq_mul_right hb
      rw [he,mul_assoc _ D b,mul_comm D b,h₂,mul_assoc,←sq]
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<X)
    rw [hx] at h₃ ⊢
    nlinarith only [h₃]
  right
  have h₂ : b≤(k-1)*(4*D)^2 := by
    obtain ⟨h₃,h₄⟩ := factors_mod hx hd hb he hk hk'
    rcases lt_trichotomy k 4 with hh|hh|hh
    · exact (Nat.le_of_dvd (Nat.mul_pos (by omega)
        (pow_pos (by omega) _)) h₄).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
    · exact (h' hh).elim
    exact (Nat.le_of_dvd (Nat.mul_pos (by omega)
      (pow_pos (by omega) _)) h₃).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  apply Nat.le_of_mul_le_mul_left _ hk'
  rw [←hk]
  have h₃ := Nat.mul_le_mul_right D h₂
  have h₄ : (k-1)*(4*D)^2*D+16*D^3=k*(16*D^3) := by
    calc
      _ = ((k-1)+1)*(16*D^3) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hk']
  have h₅ := pow_pos hd 3
  omega

end A211384Composite

#print axioms A211384Composite.pell_gap
