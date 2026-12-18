import A211384Odd24Core

namespace A211384Odd24
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}


open A211384Reflect19.Aligned

open A211384Tri A211384Odd22
variable {s : ℕ}
variable {K L H U V X Y Z B D j : ℕ}

/-- Write R for the last two increments. A rise controls the sum of
the factors of a(2d). -/
theorem Step.sum_bound (h : Step X Y B Z H L K U) : K+Z≤K*Z-L*B+1 := by
  have h₀ := Nat.mul_le_mul_right Z h.high
  have h₁ := Nat.mul_le_mul_left L h.order.2.2
  have h₂ := Nat.mul_le_mul_left K h.order.2.2
  have h₃ := Nat.mul_le_mul_right B h.high
  have h₅ : K≤L+1 ∨ L+2≤K := by omega
  rw [Nat.succ_mul] at h₀ h₃
  rw [Nat.mul_succ] at h₁ h₂
  rcases h₅ with h₅|h₅
  · omega
  have h₆ := Nat.mul_le_mul_right Z (by omega : L+2≤K)
  rw [add_mul] at h₆
  have h₇ := Nat.mul_le_mul_left (K-L-1) (show 1≤Z from by have := h.order.2.2;omega)
  rw [mul_one,Nat.sub_mul,one_mul,Nat.sub_mul] at h₇
  omega

/-- A rise bounds the ratio between the preceding odd term and the
large prime term in terms of the two-step increase alone. -/
theorem amgm (hk : K+Z≤D) (hd : D≤4*t) :
    K*Z≤D*t ∧ K*Z≤4*t^2 := by
  have h₀ := Nat.mul_le_mul hk (hk.trans hd)
  have h₁ := Nat.mul_le_mul hd (le_refl t)
  have h₂ : 4*(K*Z)≤(K+Z)*(K+Z) := by
    zify
    nlinarith [sq_nonneg ((K:ℤ)-(Z:ℤ))]
  have h₃ : K*Z≤D*t := by
    rw [mul_left_comm D 4] at h₀
    omega
  exact ⟨h₃,h₃.trans (h₁.trans_eq (by ring))⟩

theorem bounds (hu : Bad (2*d)) (hp : q.Prime) (hd : 2*d-1=3*q)
    (hr : mult 2 (d-1)< mult 2 d) :
    let R := a (2*d)-a (2*(d-1))
    mult 2 d+a d≤R+1 ∧ R+1≤4*a q ∧
    a (2*d)≤(R+1)*a q ∧ a (2*d)≤4*a q^2 := by
  intro R
  have h := step hu hp hd hr
  have h₀ := h.sum_bound
  have h₁ := h.greedy
  rw [←mult_eq,←mult_eq] at h₀ h₁
  have hn : 5000000<2*d := lt_of_not_ge fun h => bounded _ h hu
  have h₂ := OMA.A211384.prime_increment q (by omega) hp
  have h₃ := even_three (dvd_mul_right 2 d)
  have h₄ := even_three (dvd_mul_right 2 (d-1))
  have h₅ := odd_prime_mod hp (by omega)
  have h₆ : R+1≤4*a q := by unfold R;omega
  refine ⟨h₀,h₆,?_⟩
  rw [mult_eq 2 d]
  exact amgm h₀ h₆

end A211384Odd24
#print axioms A211384Odd24.Step.sum_bound
#print axioms A211384Odd24.amgm
#print axioms A211384Odd24.bounds
