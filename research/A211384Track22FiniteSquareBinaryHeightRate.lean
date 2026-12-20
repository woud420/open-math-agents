import A211384Track22FiniteSquareBinaryHeightBox

/-!
# Growth compared with every power of the index

For L=⌊log₂ x⌋ and k=⌊log₂ L⌋+1, choose v=⌊log₂ k⌋+1.
The free parameter u trades a loss of 1/u in the exponent
for a factor of u in the bound on r.
-/
namespace A211384Rounding

variable {L k x r u v n m : ℕ}

theorem binaryHeight_small (hL : 1≤L) (hk : L<2^k) (ht : k<2^v)
    (hr : r≤L) : binaryHeight r≤1+512*(k*v)*r := by
  have h₀ : k>0 := by by_contra! he;rw [show k=0 by omega,Nat.pow_zero] at hk;omega
  have h₁ : Nat.log 2 r<k := by
    by_cases he : r=0
    · simp [he,h₀]
    exact Nat.log_lt_of_lt_pow he (by omega)
  have h₂ := Nat.log_lt_of_lt_pow (by omega : Nat.log 2 r+1≠0)
    (by omega : Nat.log 2 r+1<2^v)
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (by omega) (by omega)))) _

theorem Prior.height_rate (h : Prior n)
    (hx : x<n) (hL : L≤Nat.log 2 x)
    (hu : 1≤u) (hk : L<2^k) (ht : k<2^v)
    (ha : u*(2+512*(k*v)*r)≤L) :
    (r+1)^((u-1)*L)≤a x^u := by
  have h₀ := Nat.le_mul_of_pos_left (2+512*(k*v)*r) hu
  have h₁ : 0<k := by by_contra! he;rw [show k=0 by omega,Nat.pow_zero] at hk;omega
  have h₂ : 0<v := by by_contra! he;rw [show v=0 by omega,Nat.pow_zero] at ht;omega
  have h₃ := Nat.le_mul_of_pos_left r (Nat.mul_pos (by decide : 0<512) (Nat.mul_pos h₁ h₂))
  have h₄ := binaryHeight_small (by omega : 1≤L) hk ht (by omega : r≤L)
  have h₅ := Nat.mul_le_mul_left u (by omega : binaryHeight r+1≤2+512*(k*v)*r)
  have h₆ : 0<x := by by_contra! he;rw [show x=0 by omega,Nat.log_zero_right] at hL;omega
  have h₇ := Nat.pow_le_pow_left (h.height_log h₆ hx r) u
  rw [←Nat.pow_mul,Nat.mul_comm _ u,Nat.mul_sub] at h₇
  have h₈ := Nat.mul_le_mul_left u hL
  rw [Nat.sub_mul,Nat.one_mul]
  exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) h₇

theorem Prior.height_power (h : Prior n)
    (hx : x<n) (hL : L≤Nat.log 2 x) (hu : 1≤u)
    (hk : L<2^k) (ht : k<2^v) (hr : 2^m≤r+1)
    (ha : u*(2+512*(k*v)*r)≤L) :
    2^(m*((u-1)*L))≤a x^u := by
  rw [Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_left hr _) (h.height_rate hx hL hu hk ht ha)

end A211384Rounding
#print axioms A211384Rounding.binaryHeight_small
#print axioms A211384Rounding.Prior.height_rate
#print axioms A211384Rounding.Prior.height_power
