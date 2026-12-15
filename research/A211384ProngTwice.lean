import A211384ProngStart

/-!
# A drop at twice a prime forces small doubling quotients at and before the prime
-/
namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem twice_prime {r : ℕ} (hr : r.Prime) (hl : 5≤r)
    (hv : mult 2 (2*r)=2) (hw : 2 < mult 2 (2*r-1)) :
    let K := mult 2 r
    let L := mult 2 (r-1)
    (K=3 ∨ K=6) ∧ L≤4 ∧ (K=3 → L=2) ∧
      a (4*r)=2*K*a r ∧ a (3*r)<2*K*a r ∧
      (∀ x, r≤x → x≤2*r → mult 2 x≤2*K) := by
  intro K L
  obtain ⟨hg,hM,_⟩ := drop_two (by omega) hv hw
  have h₀ := twice_modulus hr
  have h₁ : a (2*r)≤6*a r := by omega
  have h₂ : a (2*r)=K*a r := mult_eq 2 r
  have h₃ : K≤6 := Nat.le_of_mul_le_mul_right (h₂.symm.trans_le h₁) (pos _ hr.pos)
  have h₄ : 2≤K := mult_lower hr.pos 2
  have h₅ : 3∣K := prime_multiple hr (by omega)
  have h₆ : K=3 ∨ K=6 := by omega
  have h₇ : a (4*r)=2*K*a r := by
    rw [show 4*r=2*(2*r) by omega,mult_eq 2 (2*r),hv,h₂,mul_assoc]
  have h₈ := increasing (show 2*(r-1)<2*r-1 by omega)
  rw [mult_eq 2 (r-1)] at h₈
  have h₉ := OMA.A211384.prime_increment r (by omega) hr
  have h₁₀ : 6≤a (r-1) := le_trans (by decide +kernel : 6≤a 4)
    (increasing.monotone (by omega))
  have h₁₁ : L≤4 := by
    by_contra! h
    have := Nat.mul_le_mul_right (a (r-1)) (show 5 ≤ mult 2 (r-1) by exact h)
    omega
  refine ⟨h₆,h₁₁,?_,h₇,(increasing (by omega : 3*r<4*r)).trans_eq h₇,?_⟩
  · intro hk
    rw [hk] at h₂
    have h₁₂ := mult_lower (show 0<r-1 by omega) 2
    by_contra! h
    have := Nat.mul_le_mul_right (a (r-1)) (show 3 ≤ mult 2 (r-1) by unfold L at h;omega)
    unfold L at *
    omega
  intro x hx hx'
  have h₁₂ := increasing.monotone (show 2*x≤4*r by omega)
  rw [mult_eq 2 x,h₇] at h₁₂
  exact Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ (increasing.monotone hx)).trans h₁₂) (pos _ hr.pos)

#print axioms twice_prime
end A211384Prong
