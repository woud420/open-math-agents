import A211384Track22FinitePowerBandCost

/-!
# A simultaneous alternative for all divisors of an interval

The same missing factor U works for every multiple m of q
dividing both endpoints. The witness t can depend on m.
-/

namespace A211384Rounding.PowerLoss

variable {m x z i j q U L R V : ℕ}

structure BandWitness (m x z t : ℕ) : Prop where
  left : x < t
  right : t ≤ z
  fall : Q m z < Q m (t-1)
  fixed : ∀ k, t ≤ k → k ≤ z → Q m k = Q m z
  cost : a (t-1) < Q m z * (a t-a (t-1))
  cap : a t ≤ Q m z * modulus t

theorem band_witness (hm : 0 < m) (hx : 2 ≤ x) (hxz : x < z)
    (hw : a (m*z) ≤ a (m*x)+a x)
    (hd : Q m z < Q m x) : ∃ t, BandWitness m x z t := by
  obtain ⟨t,h₁,h₂,h₃,h₄⟩ := band_last hxz hw hd
  have hh := band_cost hm (by omega) (h₄ t le_rfl h₂) h₃
  exact ⟨t,h₁,h₂,h₃,h₄,hh,band_multiplier (by omega) hh⟩

theorem band_all (hL : 0 < L) (hLR : L < R) (hq : 0 < q)
    (hf : ¬ Q q (R/q) ∣ a R-a L) (hd : q ∣ m) (he : m*x = L)
    (he' : m*z = R) (hx : 2 ≤ x) (hw : a R ≤ a L+a x) :
    ∃ t, BandWitness m x z t := by
  subst L
  subst R
  have hm := Nat.pos_of_mul_pos_right hL
  have hl := Nat.lt_of_mul_lt_mul_left hLR
  exact band_witness hm hx hl hw (band_strict hl hw
    (final_quotient_dvd (by omega) hq hd) hf)

theorem BandWitness.composite {t : ℕ} (h : BandWitness m x z t)
    (hx : 2 ≤ x) (hb : Q m z ≤ a x) : ¬ t.Prime := by
  intro ht
  have h₀ := h.left
  have hc := h.cost
  rw [prime_step (prime_iff.mpr ht) (by omega),Nat.add_sub_cancel_left,Nat.mul_one] at hc
  have := term_mono (show x ≤ t-1 by omega)
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.band_all
#print axioms A211384Rounding.PowerLoss.BandWitness.composite
