import A211384Track22FiniteOrbitSpanFull

/-!
# A common lower bound on the remaining multipliers after any single deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_span_uniform (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i)
    (hp : 32*(4*i)^2≤p) (hq : 32*(4*i)^2≤q) (hw : 8*(4*i)≤z-1)
    (hb : 192*z.sqrt*i≤q) (hx : x∣z) (hl : x<z) :
    a (z-1)^(i-2)*Nat.gcd (a (q*x)) (a z)≤trimFuel q z x := by
  have he := Nat.pos_of_dvd_of_pos hx (by omega : 0<z)
  obtain ⟨r,hr⟩ := hx
  rw [Nat.mul_comm] at hr
  have h₀ : 1<r := by
    by_contra! hu
    have := Nat.mul_le_mul_right x hu
    omega
  by_cases ht : r=2
  · subst r
    subst z
    obtain ⟨h₁,_,h₂⟩ := h.step_resets (by omega) (by omega) hs hf
    exact h.orbit_span_trim hi hp hq (by omega)
      (by rw [show 2*x-(2*x-1)=1 by omega,Nat.mul_one];exact hw)
      hb (h.modulus_square_high hz hs hf hh) h₁ h₂
  have h₁ := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (by omega : i≤4*i) 2)
  exact h.orbit_third hz hs hf hh hi (le_trans h₁ hp) (le_trans h₁ hq)
    (by omega) hr (by omega)

theorem Peak.orbit_span_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i)
    (hp : 32*(4*i)^2≤p) (hq : 32*(4*i)^2≤q) (hw : 8*(4*i)≤z-1)
    (hb : 192*z.sqrt*i≤q) (hx : x∣z) (hl : x<z)
    (ht : trimFuel q z x<a (z-1)^(i-2)*Nat.gcd (a (q*x)) (a z)) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc fun hf=>not_lt_of_ge
    (h.orbit_span_uniform hz hs hf hh hi hp hq hw hb hx hl) ht

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_span_uniform
#print axioms A211384Rounding.Peak.orbit_span_descent
