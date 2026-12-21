import A211384Track22FiniteReturnPitchPrefix

/-!
# An exact feasibility criterion for nondecreasing pitch multiples
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ReturnPitchPath (f : Nat → Nat) : Nat → Nat → Nat → Nat → Prop
  | 0, _, l, k => l≤k
  | w+1, j, l, k => ∃ v, returnPrefixPitch f j∣v ∧ v≤k ∧ ReturnPitchPath f w (j-1) l v

theorem return_pitch_back_mono {f : Nat → Nat} (h : u≤v) (w j : Nat) :
    returnPitchBack f w j u≤returnPitchBack f w j v := by
  induction w generalizing u v j with
  | zero => exact h
  | succ w ih =>
    rw [returnPitchBack,returnPitchBack]
    exact ih ((round_ge (Nat.dvd_mul_left ..)).mpr (Nat.le_trans (Nat.div_mul_le_self ..) h)) _

/-- The backward bound is sharp given just the prefix pitches and monotonicity. -/
theorem return_pitch_path {f : Nat → Nat} :
    ReturnPitchPath f w j b k ↔ b≤returnPitchBack f w j k := by
  induction w generalizing j k with
  | zero => exact Iff.rfl
  | succ w ih =>
    rw [ReturnPitchPath,returnPitchBack]
    constructor
    · rintro ⟨v,hd,hl,hv⟩
      exact Nat.le_trans (ih.mp hv) (return_pitch_back_mono ((round_ge hd).mpr hl) _ _)
    intro hh
    exact ⟨_,Nat.dvd_mul_left ..,Nat.div_mul_le_self ..,ih.mpr hh⟩

theorem Peak.return_pitch_band (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^161≤q^41)
    {f : Nat → Nat} (hp : ∀ d, 1≤d → d<q*z → f d=a d) :
    Q 2 z*tieGap q z≤returnPitchBack f (q-1) (q*z-1) (packCeiling z) := by
  have hv := h.pair.right.large
  have hh := Nat.mul_le_mul_left q hz
  have hx : q*z-1-(q-1)=q*(z-1) := by rw [Nat.mul_sub,Nat.mul_one];omega
  obtain ⟨ho,_,hl,_⟩ := h.return_tie_band hz hb hs hf he hq
  have ht := (h.return_trace_edge hz hb hs hf ho (dvd_refl (z-1))).1
  have hu := Nat.le_trans hl ht
  rw [←hx] at hu
  apply Nat.le_trans hu
  apply return_pitch_back (by omega) (fun d h₁ h₂=>hp _ h₁ (by omega))
  · intro i h₁ h₂
    exact h.return_slope_order hz hb hs hf he (by omega) (by omega) (by omega)
  exact h.pack_fan_le hz hb hs hf (by omega) (by decide : ¬2∣1) (by omega) (by omega)

theorem Peak.return_pitch_band_descent (h : Peak 2 q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^161≤q^41)
    {f : Nat → Nat} (hp : ∀ d, 1≤d → d<q*z → f d=a d)
    (hl : returnPitchBack f (q-1) (q*z-1) (packCeiling z)<Q 2 z*tieGap q z) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent hz hc
  intro hf
  exact Nat.not_le_of_gt hl (h.return_pitch_band hz (by omega) hs hf he hq hp)

end A211384Rounding
#print axioms A211384Rounding.return_pitch_back_mono
#print axioms A211384Rounding.return_pitch_path
#print axioms A211384Rounding.Peak.return_pitch_band
#print axioms A211384Rounding.Peak.return_pitch_band_descent
