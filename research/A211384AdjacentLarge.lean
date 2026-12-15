import A211384AdjacentRound

/-!
# A simple threshold for the cofactor gap
-/
namespace A211384Adjacent
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem reserve_cube (l r : ℕ) :
    3*reserve l r+l^3≤(l+r)^3 := by
  induction r with
  | zero => simp [reserve]
  | succ r ih =>
    have h₀ : 3*((l+r+1)*(l+r-1))+(l+r)^3≤(l+r+1)^3 := by
      have h₁ := Nat.mul_le_mul_left (l+r+1) (Nat.sub_le (l+r) 1)
      nlinarith only [h₁]
    rw [reserve,mul_add,←add_assoc l]
    omega

theorem reserve_square (l r : ℕ) : reserve l r≤r*(l+r)^2 := by
  induction r with
  | zero => simp [reserve]
  | succ r ih =>
    have h₀ := Nat.mul_le_mul_left r (Nat.pow_le_pow_left
      (show l+r≤l+(r+1) by omega) 2)
    have h₁ : (l+r+1)*(l+r-1)≤(l+(r+1))^2 := by
      rw [sq];exact Nat.mul_le_mul (by omega) (by omega)
    rw [reserve,add_mul r,one_mul]
    omega

theorem large_gap {p q k l n U V : ℕ} (hp : 0<p) (hpq : p<q) (hu : Bad n)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V) (hn : n=k*p) (hn' : n-1=l*q)
    (h : (k-1)^3≤3*p+l^3-1 ∨ k^4≤3*n ∨ (k-l-1)*(k-1)^2<p) :
    V+(k-l)≤U := by
  have h₀ : l<k := by
    by_contra! h'
    have := Nat.mul_le_mul h' hpq.le
    have := hu.1
    omega
  have h₂ := reserve_cube l (k-l-1)
  have h₃ := reserve_square l (k-l-1)
  rw [show l+(k-l-1)=k-1 by omega] at h₂ h₃
  apply round_gap hp hpq hu ha hb hn hn'
  rcases h with h|h|h
  · omega
  · rw [show k^4=k*k^3 by ring,hn,mul_left_comm 3] at h
    have := Nat.le_of_mul_le_mul_left h (by omega : 0<k)
    have h₄ := Nat.pow_lt_pow_left (by omega : k-1<k) (by decide : 3≠0)
    omega
  · omega

#print axioms reserve_cube
#print axioms reserve_square
#print axioms large_gap
end A211384Adjacent
