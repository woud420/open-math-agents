import A211384Track22FiniteTieOddOffset

/-!
# Bounds for four odd factors with least factor at least seven
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_fit_sqrt (hp : 37≤p) (hr : p<r) :
    ∃ k, 0<k ∧ ¬2∣k ∧ p≤k*k ∧ 3*(k*(k*k))≤p*r := by
  let s := Nat.sqrt p
  let k := if 2∣s then s+1 else s+2
  have h₁ : s*s≤p := Nat.sqrt_le p
  have h₂ : p<(s+1)*(s+1) := Nat.lt_succ_sqrt p
  have h₃ : 6≤s := by
    by_contra! h
    have := Nat.mul_le_mul (by omega : s+1≤6) (by omega : s+1≤6)
    omega
  have h₄ : s+1≤k ∧ k≤s+2 ∧ ¬2∣k := by unfold k;split <;> omega
  refine ⟨k,by omega,h₄.2.2,Nat.le_trans (Nat.le_of_lt h₂) (Nat.mul_le_mul h₄.1 h₄.1),?_⟩
  by_cases hh : k≤7
  · have h₅ := Nat.mul_le_mul hh (Nat.mul_le_mul hh hh)
    have h₆ := Nat.mul_le_mul hp (by omega : 38≤r)
    omega
  have hs : 7≤s := by unfold k at hh;split at hh <;> omega
  have h₅ : 4*(k*k)≤7*p := by nlinarith [Nat.mul_le_mul h₄.2.1 h₄.2.1]
  have h₆ : 21*k≤4*r := by nlinarith
  have h₇ := Nat.mul_le_mul_left k h₅
  have h₈ := Nat.mul_le_mul_left p h₆
  rw [Nat.mul_left_comm k 4,Nat.mul_left_comm k 7,Nat.mul_comm k p] at h₇
  rw [Nat.mul_left_comm p 21,Nat.mul_left_comm p 4] at h₈
  omega

theorem tie_fit_pair (hp : IsPrime p) (hr : IsPrime r) (hl : 7≤p) (hh : p<r)
    (hf : 11≤r) (he : ¬((p=7 ∧ r=11) ∨ (p=11 ∧ r=13))) :
    ∃ j k, 0<j ∧ 0<k ∧ ¬2∣k ∧ p≤k*j ∧ 2*(k*(k*j))≤p*r ∧ ¬2∣j ∧ 3*(k*(j*j))≤p*r := by
  have h₁ := lane_small_prime hp (by omega)
  have h₂ := lane_small_prime hr (by omega)
  by_cases h₃ : 37≤p
  · obtain ⟨k,hk,ho,ha,hb⟩ := tie_fit_sqrt h₃ hh
    exact ⟨k,k,hk,hk,ho,ha,by omega,ho,hb⟩
  by_cases h₄ : p≤7
  · have := Nat.mul_le_mul hl (by omega : 13≤r)
    exact ⟨3,3,by decide,by decide,by decide,by omega,by omega,by decide,by omega⟩
  by_cases h₅ : p≤15
  · have := Nat.mul_le_mul (by omega : 11≤p) (by omega : 17≤r)
    exact ⟨3,5,by decide,by decide,by decide,by omega,by omega,by decide,by omega⟩
  by_cases h₆ : p≤21
  · have := Nat.mul_le_mul (by omega : 17≤p) (by omega : 19≤r)
    exact ⟨3,7,by decide,by decide,by decide,by omega,by omega,by decide,by omega⟩
  by_cases h₇ : p≤25
  · have := Nat.mul_le_mul (by omega : 22≤p) (by omega : 23≤r)
    exact ⟨5,5,by decide,by decide,by decide,by omega,by omega,by decide,by omega⟩
  have h₇' : p≠36 := by intro h; subst p; have := hp.factors 2 (by decide); omega
  have := Nat.mul_le_mul (by omega : 26≤p) (by omega : 27≤r)
  exact ⟨5,7,by decide,by decide,by decide,by omega,by omega,by decide,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.tie_fit_sqrt
#print axioms A211384Rounding.tie_fit_pair
