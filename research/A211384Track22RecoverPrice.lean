import A211384Track22RecoverAdjacent

/-!
# The half-index step must finance an integral quotient loss
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem Miss.binary_gap (h : Miss n 2 x w b)
    (hx : 5 ≤ x) (hi : x.Prime) (hr : 2*r+1 = x) :
    a (2*(r+1)) - a (2*r) ≤ 2*w ∧
      3 ∣ a (2*(r+1)) - a (2*r) := by
  have hw := h.prime_first hx hi
  have ha := prime_step (prime_iff.mpr hi) (by omega)
  rw [show x-1=2*r by omega] at ha
  have h₁ := divides (Nat.dvd_mul_right 2 r)
  have h₂ := divides (Nat.dvd_mul_right 2 (r+1))
  rw [show a 2=3 by decide] at h₁ h₂
  have ht := h.shortfall
  have hs := fees_at_most_two n x w
  have hl := gap (show 2*(r+1) ≤ x+w by omega)
  exact ⟨by omega,Nat.dvd_sub h₂ h₁⟩

theorem Miss.binary_price (h : Miss n 2 x w b) (hu : Below 2 x w b)
    (hx : 5 ≤ x) (hi : x.Prime) (hr : 2*r+1 = x) (hb : 2*w ≤ b) :
    Q 2 (r+1) < Q 2 r ∧ a (r+1) < Q 2 r * modulus (r+1) := by
  have hh := (h.prime_pair hu hx hi hr).2.2.2.2
  have hs := (h.binary_gap hx hi hr).1
  have he : Q 2 (r+1) < Q 2 r := by
    by_contra! hc
    have ht := Nat.mul_le_mul_left (Q 2 (r+1)) (show a r+1 ≤ a (r+1) from increases r)
    rw [Nat.mul_add,Nat.mul_one,quot] at ht
    have hl := Nat.mul_le_mul_right (a r) hc
    rw [quot] at hl
    omega
  refine ⟨he,?_⟩
  have ht := Nat.mul_le_mul_right (a (r+1)) he
  rw [Nat.succ_mul,quot] at ht
  have hg := step_le (show 3 ≤ r+1 by omega)
  rw [Nat.add_sub_cancel] at hg
  have hd := Nat.mul_le_mul_left (Q 2 r) hg
  rw [Nat.mul_add,quot] at hd
  have := strict_index (show 2*r < 2*(r+1) by omega)
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.Miss.binary_gap
#print axioms A211384Rounding.LastFall.Miss.binary_price
