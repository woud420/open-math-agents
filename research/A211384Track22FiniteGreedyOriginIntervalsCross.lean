import A211384Track22FiniteGreedyOriginIntervalsHit

/-!
# A charge at each overlapping valuation level on two different rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem origin_band_cross (hp : IsPrime p) (hq : IsPrime q)
    (hz : 0<z) (hl : l⊆primeRows z) (hi : i∈l)
    (hk : originQuadRest p b i t l≤k) (hh : k<originQuadHit p b i t)
    (hj : j∈l) (hne : j≠i) (hw : k<originQuadHit (p*q) b j t) (he : ¬q∣z/j) :
    ∃ v∈originBandSlots p q z l i,k∈originBand b t v.1 ∧ k∈originBand b t v.2 := by
  have hi' := ((prime_rows_iff hz).mp (hl hi)).1
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  obtain ⟨u,hu,hu',hu₁⟩ := origin_band_source (Nat.mul_pos hp' hi'.1) hh
  obtain ⟨v,hv,hv',hv₁⟩ := origin_band_source (Nat.mul_pos (Nat.mul_pos hp' hq')
    ((prime_rows_iff hz).mp (hl hj)).1.1) hw
  have hj' := ((prime_rows_iff hz).mp (hl hj)).1
  have hu₂ := origin_band_off hp' hz hl hu hu₁ hk
  have hv₂ := origin_band_off hp' hz hl hv hv₁ hk
  have h₀ : ∀ w, w∣p*i → w∣p*q*j → w∣p*j := by
    intro w h₃ h₄
    have h₅ := Nat.pos_of_dvd_of_pos h₃ (Nat.mul_pos hp' hi'.1)
    have h₆ : residual w (p*j)∣q :=
      (residual_spec h₅).mpr (by rw [←Nat.mul_assoc,Nat.mul_comm q];exact h₄)
    have h₇ : residual w (p*j)∣z/j :=
      (residual_spec h₅).mpr (by
        rw [Nat.mul_left_comm,Nat.div_mul_cancel hj'.2.2]
        exact Nat.dvd_trans h₃ (Nat.mul_dvd_mul_left _ hi'.2.2))
    have h₈ := (hq.factors _ h₆).resolve_right (fun h=>he (h ▸ h₇))
    have h₉ := (residual_spec h₅).mp (dvd_of_eq h₈)
    simpa using h₉

  exact ⟨(u,v),origin_band_enter hp' hq' hz hl hi hu' hu₂ (.inr ⟨j,hj,hne,hv'⟩)
    (fun h=>hu₂ j hj hne (h₀ _ hu' (Nat.dvd_trans h hv')))
    (fun h=>hv₂ j hj hne (h₀ _ (Nat.dvd_trans h hu') hv')),hu₁,hv₁⟩

end A211384Rounding
#print axioms A211384Rounding.origin_band_cross
