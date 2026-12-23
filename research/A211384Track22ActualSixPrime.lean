import A211384Track22ActualSixForce

/-!
# The exceptional margin forces a rise by at least three at the lower base
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTilt.six_forced_rise (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1)) :
    Q 3 (z-1)+3 ≤ Q 3 z ∧
    (2*Q 2 z+5 ≤ a z → Q 3 (z-1)+4 ≤ Q 3 z) := by
  obtain ⟨hl,r,_,hr,he,hs⟩ := h.six_short hp hz hu
  have hh := h.six_binary_bound hz
  have hv := (h.six_extra hp hz hu).2.1
  have h₀ := prime_step (prime_iff.mpr hp) (by omega)
  have ht := strict_index (by omega : 3*(z-1) < 3*z-1)
  rw [←quot 3 (z-1)] at ht
  rw [←quot 3 z,h₀,Nat.mul_add (Q 3 z),Nat.mul_one] at he
  rw [Nat.add_mul,Nat.one_mul] at hs
  have hd : r ≤ 4+(a z-(Q 2 z+1)) := by
    by_contra! ha
    have hl' := Nat.mul_le_mul_right (r-4) (show 4 ≤ Q 2 z by omega)
    rw [Nat.mul_sub (Q 2 z)] at hl'
    omega
  have h₁ (j : ℕ) (hj : Q 3 z ≤ Q 3 (z-1)+j) :
      4*a z < j*a (z-1)+Q 3 z+r := by
    have hm := Nat.mul_le_mul_right (a (z-1)) hj
    rw [Nat.add_mul] at hm
    omega
  constructor
  · by_contra! he'
    have := h₁ 2 (by omega)
    omega
  intro hb
  by_contra! he'
  have hm := h₁ 3 (by omega)
  have hs' := Nat.mul_le_mul_right (r-10) (show 24 ≤ Q 2 z by omega)
  rw [Nat.mul_sub (Q 2 z)] at hs'
  have h₃ : 10 ≤ r := by omega
  have h₄ := Nat.mul_le_mul_left (Q 2 z) h₃
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.six_forced_rise
