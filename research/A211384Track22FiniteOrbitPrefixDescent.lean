import A211384Track22FiniteOrbitPrefixMod

/-!
# Both sides of the rounding test from their lower halves
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_prefix_iff (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    {f : Nat → Nat} (hp : ∀ d,1≤d → d≤p*z/2 → f d=a d)
    (hq : ∀ d,1≤d → d≤q*z/2 → f d=a d) :
    (test p q z).fits (a (z-1)+2) ↔ OrbitPrefixJump f (p*z) ∧ OrbitPrefixJump f (q*z) := by
  have hu := Nat.le_mul_of_pos_left z (Nat.zero_lt_of_lt h.pair.left.large)
  have hv := Nat.le_mul_of_pos_left z (Nat.zero_lt_of_lt h.pair.right.large)
  rw [orbit_prefix_jump (by omega) hp,orbit_prefix_jump (by omega) hq]
  have h₀ := h.crossing (by omega)
  constructor
  · intro hf
    exact (h₀.ridge_reset (by omega) hs hf).2.2
  rintro ⟨hl,hr⟩
  exact h₀.reset (reset_large (by omega) hl) (reset_large (by omega) hr) (by omega)

theorem Peak.orbit_prefix_descent (h : Peak p q z) (hz : 26≤z)
    (hc : ¬Nat.Prime z) (hs : (test p q z).oneSided (a (z-1)+2))
    {f : Nat → Nat} (hp : ∀ d,1≤d → d≤p*z/2 → f d=a d)
    (hq : ∀ d,1≤d → d≤q*z/2 → f d=a d)
    (hl : ¬OrbitPrefixJump f (p*z) ∨ ¬OrbitPrefixJump f (q*z)) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent hz hc
  intro hf
  obtain ⟨h₁,h₂⟩ := (h.orbit_prefix_iff hz hs hp hq).mp hf
  exact hl.elim (fun hn=>hn h₁) (fun hn=>hn h₂)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_prefix_iff
#print axioms A211384Rounding.Peak.orbit_prefix_descent
