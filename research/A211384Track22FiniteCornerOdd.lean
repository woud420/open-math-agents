import A211384Track22FiniteCornerPay

/-!
# An odd multiplier for three applications of the preceding comparisons
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def CornerFit (p r j k : Nat) :=
  0<j ∧ 0<k ∧ ¬2∣k ∧ j≤k ∧ p≤k*j ∧ 20*(k*(k*j))≤11*(p*r)

theorem corner_sqrt_pair (hp : 29≤p) (hr : p<r) (hu : 31≤r) : ∃ j k, CornerFit p r j k ∧ ¬2∣j ∧ 28*(k*(j*j))≤11*(p*r) := by
  let s := Nat.sqrt p
  let k := if 2∣s then s+1 else s+2
  have h₁ : s*s≤p := Nat.sqrt_le p
  have h₂ : p<(s+1)*(s+1) := Nat.lt_succ_sqrt p
  have h₃ : 5≤s := by
    by_contra! h
    have := Nat.mul_le_mul (by omega : s+1≤5) (by omega : s+1≤5)
    omega
  have h₄ : s+1≤k ∧ k≤s+2 ∧ ¬2∣k := by unfold k;split <;> omega
  suffices h : 28*(k*(k*k))≤11*(p*r) by
    exact ⟨k,k,⟨by omega,by omega,h₄.2.2,Nat.le_refl _,Nat.le_trans (Nat.le_of_lt h₂)
      (Nat.mul_le_mul h₄.1 h₄.1),by omega⟩,h₄.2.2,h⟩
  by_cases hh : k≤7
  · have h₅ := Nat.mul_le_mul hh (Nat.mul_le_mul hh hh)
    have h₆ := Nat.mul_le_mul hp (by omega : 31≤r)
    omega
  have h₅ : k*k≤2*p := by nlinarith [Nat.mul_le_mul h₄.2.1 h₄.2.1]
  have h₆ : 56*k≤11*r := by
    have hs : 7≤s := by unfold k at hh;split at hh <;> omega
    nlinarith
  rw [←Nat.mul_assoc k]
  exact Nat.le_trans (Nat.mul_le_mul_left 28 (Nat.mul_le_mul_right k h₅))
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl : 28*(2*p*k)=p*(28*2*k)))
      (Nat.le_trans (Nat.mul_le_mul_left p h₆) (Nat.le_of_eq (by ac_rfl))))

theorem corner_fit_pair (hp : IsPrime p) (hr : IsPrime r) (hl : 7≤p) (hh : p<r) (hf : 11≤r) :
    ∃ j k, CornerFit p r j k ∧ ¬2∣j ∧ 28*(k*(j*j))≤11*(p*r) := by
  have h₁ := lane_small_prime hp (by omega)
  have h₂ := lane_small_prime hr (by omega)
  by_cases he : 26≤p
  · exact corner_sqrt_pair (by omega) hh (by omega)
  by_cases ha : p≤7
  · have := Nat.mul_le_mul hl hf
    exact ⟨3,3,⟨by decide,by decide,by decide,by decide,by omega,by omega⟩,by decide,by omega⟩
  by_cases hc : p≤15
  · have := Nat.mul_le_mul (by omega : 11≤p) (by omega : 13≤r)
    exact ⟨3,5,⟨by decide,by decide,by decide,by decide,by omega,by omega⟩,by decide,by omega⟩
  have := Nat.mul_le_mul (by omega : 17≤p) (by omega : 19≤r)
  exact ⟨5,5,⟨by decide,by decide,by decide,by decide,by omega,by omega⟩,by decide,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.corner_sqrt_pair
#print axioms A211384Rounding.corner_fit_pair
