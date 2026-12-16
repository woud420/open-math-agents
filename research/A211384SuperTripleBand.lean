import A211384SuperTripleSpike

/-!
# Repeated decreases at consecutive bases unless an earlier step resets to its modulus
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

def Reset (C i : ℕ) : Prop := 3 ≤ i ∧ a i=M i ∧ C*a (i-1)<M i

def NearReset (x y C d k : ℕ) : Prop :=
  ∃ i, Reset C i ∧ (x*(d-k) < i ∧ i≤x*d ∨ y*(d-k) < i ∧ i≤y*d)

theorem no_reset (hc : 2≤C) (hx : 1<x) (ht : 0<t) (hl : t≤d)
    (he : ∀ i, x*t < i → i≤x*d → ¬Reset C i) :
    a (x*d) ≤ C^(x*(d-t))*a (x*t) := by
  rw [Nat.mul_sub]
  by_contra! h
  obtain ⟨i,h₁,h₂,h₃⟩ := step (Nat.mul_le_mul_left x hl) h
  have hi : 3 ≤ i := by have := Nat.le_mul_of_pos_right x ht;omega
  exact he i h₁ h₂ ⟨hi,step_lcm hc hi h₃⟩

theorem band_loss {k : ℕ} (hc : 2≤C) (hx : 1<x) (hy : 1<y) (hd : 0<d)
    (hf : Loss x y (B*(C^(max x y*k))^2) d) (hr : ¬NearReset x y C d k)
    (ht : 0<t) (hl : t≤d) (hk : d≤t+k) : Loss x y B t := by
  have h₁ : ∀ i, x*t < i → i≤x*d → ¬Reset C i :=
    fun i h₁ h₂ h₃ => hr ⟨i,h₃,.inl ⟨lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (show d-k≤t by omega)) h₁,h₂⟩⟩
  have h₂ : ∀ i, y*t < i → i≤y*d → ¬Reset C i :=
    fun i h₁ h₂ h₃ => hr ⟨i,h₃,.inr ⟨lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (show d-k≤t by omega)) h₁,h₂⟩⟩
  by_contra he
  rcases spike hd (by omega : 0<y) ht hl he hf with h|h
  · exact h.not_ge ((no_reset hc hx ht hl h₁).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul (le_max_left ..) (by omega)))))
  exact h.not_ge ((no_reset hc hy ht hl h₂).trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul (le_max_right ..) (by omega)))))

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.no_reset
#print axioms SuperGrowth.Triple.band_loss
