import A211384Track22FiniteReturnSilentBoth

/-!
# Contiguous stretches of compatible greedy pitches
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def returnPitch (i w : Nat) := (Finset.Icc i (i+w)).lcm (K 2)

/-- A constant stretch forces all of its pitches to fit in a single integer
between the two endpoint quotients. -/
theorem Peak.return_pitch (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hl : q*(z-1)≤ i) (hu : i+w<q*z)
    (hw : Q 2 i=Q 2 (i+w)) :
    returnPitch i w ∣ Q 2 i ∧ Q 2 (q*(z-1))≤Q 2 i ∧ Q 2 i≤packCeiling z := by
  have hq := h.pair.right.large
  have hx := Nat.mul_le_mul (by omega : 2≤q) (by omega : 2≤z-1)
  refine ⟨Finset.lcm_dvd ?_,h.return_slope_order hz hb hs hf he (Nat.le_refl _) hl (by omega),
    h.pack_fan_le hz hb hs hf (by omega) (by decide : ¬2∣1) (by omega) (by omega)⟩
  intro t ht
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp ht
  have h₃ := h.return_slope_order hz hb hs hf he hl h₁ (by omega)
  have h₄ := h.return_slope_order hz hb hs hf he (by omega) h₂ hu
  rw [show Q 2 i=Q 2 t by omega]
  exact pitch_dvd (by decide) (by omega)

/-- If a monotone integer sequence never stays constant for w steps,
then m disjoint blocks force at least m jumps. -/
theorem return_blocks {f : Nat → Nat}
    (h : ∀ i, x≤ i → i+w≤y → f i<f (i+w)) (hh : x+w*m≤y) :
    f x + m ≤ f (x+w*m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc x (w*m) w] at hh ⊢
    have h₀ := h (x+w*m) (by omega) hh
    have h₁ := ih (by omega)
    omega

end A211384Rounding
#print axioms A211384Rounding.Peak.return_pitch
#print axioms A211384Rounding.return_blocks
