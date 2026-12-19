import A211384Track22InterpPackAligned
import A211384Track22SpanPrimeBack

/-!
# Ruling out every odd multiple of the base predecessor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.pack_odd_prefix (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (ho : ¬2∣z) (hu : 2*z≤q) (hi : 1<i)
    (hv : Q 2 z≤Q 2 i) (hh : ¬2∣d) : q-1≠d*i := by
  have hq := h.pair.right.large
  have hq' := h.pair.odd
  have hc : ¬IsPrime z := by
    intro ht
    have := h.step_strict (by omega) hb hs hf
    have := prime_step ht (by omega)
    have := positive (by omega : 0<z-1)
    omega
  have ha := Nat.le_mul_of_pos_right (Q 2 z) (positive (by omega : 0<z))
  rw [quot] at ha
  have := Nat.le_trans ha (term_mono hu)
  have := positive (by decide : 0<2)
  exact fun hd=>Nat.not_le_of_lt (h.predecessor_low hc (.inr ho)
    (h.step_resets (by omega) hb hs hf).2.2 (by omega) (by omega) hi hd (.inr hh)) hv

theorem Peak.pack_odd_ratio (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hh : ¬2∣d) : q-1≠d*(z-1) := by
  intro hd
  have hq := h.pair.right.large
  have hq' := h.pair.odd
  have hp := odd_prime_not_even h.pair.right (by omega)
  have ho : ¬2∣z := by
    have hi := (twoPrime.coprime_of_not_dvd hh).dvd_of_dvd_mul_left
      (by rw [←hd];omega : 2∣d*(z-1))
    omega
  have hd' : 3≤d := by
    by_cases h₁ : d=1
    · rw [h₁,Nat.one_mul] at hd
      have ht : q=z := by omega
      subst q
      have := h.step_strict (by omega) hb hs hf
      have := prime_step h.pair.right (by omega)
      have := positive (by omega : 0<z-1)
      omega
    omega
  have := Nat.mul_le_mul_right (z-1) hd'
  exact h.pack_odd_prefix hz hb hs hf ho (by omega) (by omega : 1<z-1)
    (Nat.le_of_eq ((h.strict_or_half hz hb hs hf).1.resolve_left (Nat.not_lt_of_ge he)).1.symm)
    hh hd

end A211384Rounding
#print axioms A211384Rounding.Peak.pack_odd_prefix
#print axioms A211384Rounding.Peak.pack_odd_ratio
