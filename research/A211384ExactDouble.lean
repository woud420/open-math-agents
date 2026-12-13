import A211384ExactShort
import A211384Jump

/-!
# Simultaneous restrictions at 2p−2, 2p, and 2p+1

If p is a Sophie Germain prime and a(p²)=a(p)², the doubling
multiplier k at p divides the doubling multiplier h at (p−1)/2.
The multiplier l at p−1 is strictly smaller than k and is coprime
to 3. When h=k, the total increment at the reversed crossing for
2p+1 is exactly a((p−1)/2).
-/

namespace A211384ExactDouble
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1400000

theorem pair {p k l : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : a (p^2) = (a p)^2) (hk : a (2*p) = k*a p)
    (hl : a (2*(p-1)) = l*a (p-1)) :
    3 ∣ k ∧ ¬3 ∣ l ∧ 2 ≤ l ∧ l < k ∧ k ∣ a (p-1) ∧ l ∣ a p+1 ∧
    (A211384Jump.jump p ≤ a p → k=l+1 ∨ k=l+2) := by
  have hy := positive (p-1) (by omega)
  have hx := positive p hp.pos
  have h₂ : 2 ∣ p-1 := by obtain ⟨i,hi⟩ := hp.odd_of_ne_two (by omega); omega
  have h₂' : 2 ∣ p+1 := by omega
  have h₃ := (show 3 ∣ a 2 by decide).trans (term_dvd h₂)
  have hu := OMA.A211384.prime_increment p hp3 hp
  have h₄ := (show 3 ∣ a 2 by decide).trans (term_dvd (dvd_mul_right 2 p))
  rw [hk] at h₄
  have hk₃ := (Nat.prime_three.dvd_mul.mp h₄).resolve_right (by omega)
  obtain ⟨h₅,h₆,_⟩ := A211384SquareInterval.equality hp hp3
    (A211384GapDescent.equality hp hp3 he) he
  have hk' : k ∣ a (p-1) := by
    have hd := term_dvd (show 2*p ∣ p*(p-1) by rw [mul_comm p]; exact Nat.mul_dvd_mul h₂ dvd_rfl)
    rw [h₅,hk] at hd
    exact Nat.dvd_of_mul_dvd_mul_right hx hd
  have hl' : l ∣ a p+1 := by
    have hd := term_dvd (show 2*(p-1) ∣ p^2-1 by
      rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
      exact Nat.mul_dvd_mul h₂' dvd_rfl)
    rw [h₆,hl,mul_comm l] at hd
    exact Nat.dvd_of_mul_dvd_mul_left hy hd
  have hl₃ : ¬3 ∣ l := fun h => by have := h.trans hl'; omega
  obtain ⟨hl₂,_,_,_,ht⟩ := A211384Jump.window hp hp3 hk hl
  obtain ⟨hlk,_,hw⟩ := ht (Nat.le_of_dvd hy hk')
  have hlk' : l < k := by omega
  refine ⟨hk₃,hl₃,hl₂,hlk',hk',hl',?_⟩
  intro hj
  by_contra! hn
  have hh : 4 ≤ k-l := by omega
  have := Nat.mul_le_mul_right (a p) hh
  omega

theorem sophie {p i k l : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hi : p-1 = 2*i) (ht : (2*p+1).Prime)
    (he : a (p^2) = (a p)^2) (hk : a (2*p) = k*a p)
    (hl : a (2*(p-1)) = l*a (p-1)) :
    3 ∣ k ∧ l < k ∧ k*a i ∣ a (p-1) ∧
    a (i*(2*p+1)) = a (p*(p-1))+a (p-1)/k ∧
    3*a i ≤ a (p-1) := by
  obtain ⟨hk₃,_,hl₂,hlk,_,_,_⟩ := pair hp hp3 he hk hl
  have hij : p-1 = i*2 := by omega
  have h₁ := A211384ExactLattice.prime hp hp3 hij he hk ht
  have h₂ := Nat.mul_div_cancel' (term_dvd (show i ∣ p-1 from ⟨2,hij⟩))
  have h₃ : k*a i ∣ a (p-1) := by
    rw [mul_comm,← h₂]
    exact Nat.mul_dvd_mul dvd_rfl h₁
  have h₄ := OMA.A211384.prime_increment _ (by omega) ht
  rw [Nat.add_sub_cancel] at h₄
  have h₅ : a (2*p+1)-a (2*p) = 1 := by omega
  have h₆ : 1 ≤ k^2 := Nat.one_le_pow _ _ (by omega)
  have h₇ := (A211384ExactLattice.lattice hp hp3 hij he hk
    (by decide : 0 < 1) (by decide) (by rwa [h₅])).1
  have h₈ := (A211384SquareInterval.equality hp hp3
    (A211384GapDescent.equality hp hp3 he) he).1
  refine ⟨hk₃,hlk,h₃,?_,Nat.le_of_dvd (positive _ (by omega))
    ((Nat.mul_dvd_mul hk₃ dvd_rfl).trans h₃)⟩
  rw [h₅,mul_one,← h₈] at h₇
  exact h₇

end A211384ExactDouble
