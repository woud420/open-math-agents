import A211384ExactCRT

/-!
# Product identity transported to a prime of the form jp+1

At exact equality and p−1=ij, the two products a(jp)·a(i) and
a(jp+1)·a(i) have the same positive multiplier b in the terms at
i(jp)=p(p−1) and i(jp+1), respectively.
-/

namespace A211384ExactChain
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1300000

theorem factor {p i j k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hi : p-1 = i*j) (ht : (j*p+1).Prime)
    (he : a (p^2) = (a p)^2) (hk : a (j*p) = k*a p) :
    ∃ b, 0 < b ∧ a (p-1) = k*a i*b ∧
      a (i*(j*p+1)) = a i*a (j*p+1)*b := by
  have hj := Nat.pos_of_mul_pos_left (show 0 < i*j by omega)
  have hy := positive (p-1) (by omega)
  obtain ⟨b,hb⟩ := A211384ExactLattice.prime hp hp3 hi he hk ht
  have h₁ := Nat.mul_div_cancel' (term_dvd (show i ∣ p-1 from ⟨j,hi⟩))
  rw [hb] at h₁
  have h₂ : a (p-1) = k*a i*b := by rw [← h₁]; ring
  have h₃ := Nat.pos_of_mul_pos_left (show 0 < k*a i*b by omega)
  have h₄ := Nat.le_mul_of_pos_left p hj
  have h₅ := OMA.A211384.prime_increment _ (by omega) ht
  rw [Nat.add_sub_cancel] at h₅
  have h₆ : a (j*p+1)-a (j*p) = 1 := by omega
  have hk₀ := Nat.pos_of_mul_pos_right
    (show 0 < k*a p by rw [← hk]; exact positive _ (Nat.mul_pos hj hp.pos))
  have h₇ := (A211384ExactLattice.lattice hp hp3 hi he hk
    (by decide : 0 < 1) hj (by rw [h₆]; exact Nat.one_le_pow _ _ hk₀)).1
  refine ⟨b,h₃,h₂,?_⟩
  rw [h₇,h₆,h₅,hk,h₂,mul_assoc k (a i) b,Nat.mul_div_cancel_left _ hk₀]
  ring

end A211384ExactChain
