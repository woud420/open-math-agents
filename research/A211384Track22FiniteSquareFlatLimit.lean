import A211384Track22FiniteSquareFlatCost
import A211384Track22FiniteEndSmallCube

/-!
# The constant doubling quotient exceeds the exponent

If a(p²)=a(p)^m at a unit step, then a bound k≥37 on the doubling
quotient throughout [pj,pj+j] must satisfy m<k. There is no upper
cutoff on m.
-/
namespace A211384Rounding

variable {p j k n m : Nat}

private theorem flat_six (hk : 37≤k) : k^6<2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h₁ := Nat.pow_le_pow_left (by omega : 37*(k+1)≤38*k) 6
    rw [Nat.mul_pow,Nat.mul_pow] at h₁
    have h₂ := Nat.mul_le_mul_right (k^6) (by decide : 38^6≤37^6*2)
    have h₃ := Nat.mul_lt_mul_of_pos_left ih (by decide : 0<37^6*2)
    rw [Nat.pow_succ' (m:=2) (n:=k)]
    apply Nat.lt_of_mul_lt_mul_left (a:=37^6)
    rw [←Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt (Nat.le_trans h₁ h₂) h₃

private theorem flat_powers (hk : 37≤k) (hp : 324≤p)
    (hu : p*p*p≤a p) : k^(16*(Nat.log 2 p+1))<a p^k := by
  have h₀ := Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^8≤p)
  have h₁ := Nat.pow_log_le_self 2 (by omega : p≠0)
  have h₂ := Nat.pow_le_pow_left h₁ 3
  rw [←Nat.pow_mul,show p^3=p*p*p by rw [Nat.pow_succ,Nat.pow_two]] at h₂
  have h₃ : 16*(Nat.log 2 p+1)≤Nat.log 2 p*3*6 := by omega
  have h₄ := Nat.pow_le_pow_right (by omega : 0<k) h₃
  rw [Nat.mul_comm _ 6,Nat.pow_mul k 6] at h₄
  have h₅ := Nat.pow_lt_pow_left (flat_six hk) (by omega : Nat.log 2 p*3≠0)
  rw [←Nat.pow_mul 2,Nat.mul_comm k,Nat.pow_mul 2] at h₅
  exact Nat.lt_of_le_of_lt h₄ (Nat.lt_of_lt_of_le h₅
    (Nat.pow_le_pow_left (Nat.le_trans h₂ hu) k))

theorem SquareFlat.exponent (h : SquareFlat p j k) (hp : 324≤p) (hk : 37≤k)
    (he : p=2*j+1) (hh : a (p*p)=a (p*p-1)+1)
    (hr : a (p*p)=a p^m) : m<k := by
  have h₀ := Nat.mul_le_mul_left p (by omega : 1≤j)
  rw [Nat.mul_one] at h₀
  have h₁ := h.before.small_cube hp (by omega)
  have h₂ := h.top (by omega) he hh
  rw [hr] at h₂
  apply Nat.lt_of_not_ge
  intro hm
  exact Nat.not_le_of_lt (flat_powers hk hp h₁)
    (Nat.le_trans (Nat.pow_le_pow_right (positive (by omega : 0<p)) hm) h₂)

end A211384Rounding
#print axioms A211384Rounding.SquareFlat.exponent
