import A211384Track22RecoverScaleFour

/-!
# Only doubled primes and products with a third factor can pay in the slow interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter

theorem PaidFall.pair_price (hi : PaidFall z t i) (hz : 2 < z)
    (hr : r.Prime) (hs : s.Prime) (he : i = r*s) :
    a t < 18*z*(a r*a s) := by
  have hx := hi.left
  have hj := step_le (show 3 ≤ i by omega)
  have hu := semi_mod (prime_iff.mpr hr) (prime_iff.mpr hs)
  rw [←he] at hu
  exact hi.jump.trans_le (Nat.mul_le_mul_left _ (by omega))

theorem scale_small_base :
    ∀ᶠ z : ℕ in atTop, ∀ n x y t i r s, FirstTie n z x y → t < n →
      PaidFall z t i → r.Prime → s.Prime → i=r*s → r ≤ s → r ≤ 3 := by
  obtain ⟨w,hw⟩ := eventually_atTop.mp (scale_split 18)
  filter_upwards [eventually_ge_atTop w] with z hz
  intro n x y t i r s h ht hi hr hs he hh
  have hx := hi.left
  have hy := hi.right
  by_contra! hu
  have hh' := hw i (by omega) _ _ _ _ h (by omega) r s hu hh he
  have hc := hi.pair_price h.after_two hr hs he
  exact hc.not_ge (((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 18 hx.le)).trans
    hh'.le).trans (term_mono hy))

theorem scale_three (c : ℕ) :
    ∀ᶠ z : ℕ in atTop, ∀ n q b s, SlowLoss n z q →
      (2*z+2)/3 ≤ b → 4*b ≤ 3*z → z < 3*s → 3*s ≤ 2*b →
      c*z*a s < a (2*b) := by
  obtain ⟨w,hw⟩ := eventually_atTop.mp (scale_double ((6*c)^5))
  filter_upwards [eventually_ge_atTop (3*w+3)] with z hz
  intro n q b s h hb hl hx hy
  have hn := h.first.binary.1
  have hh := h.wide
  have hg := h.high
  have hs := hw s (by omega) _ _ _ _ h.first (by omega)
  have ht := hw b (by omega) _ _ _ _ h.first (by omega)
  have hv : 2*(c*z) < Q 2 b*Q 2 s := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 5 ≠ 0)).mp
    rw [Nat.mul_pow (Q 2 b)]
    refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_lt_of_lt ht hs)
    by_cases hc : c=0
    · simp [hc]
    have ha : 2*(c*z) ≤ 6*c*s :=
      (by ring : 2*(c*z)=2*c*z).le.trans ((Nat.mul_le_mul_left (2*c) hx.le).trans_eq (by ring))
    have he : s^2 ≤ (6*c)^5*b^3 := (Nat.pow_le_pow_left (by omega : s ≤ b) 2).trans
      ((Nat.pow_le_pow_right (by omega : 0<b) (by decide : 2≤3)).trans
        (Nat.le_mul_of_pos_left _ (by positivity)))
    exact (Nat.pow_le_pow_left ha 5).trans
      ((by ring : (6*c*s)^5=s^2*((6*c)^5*s^3)).le.trans (Nat.mul_le_mul_right _ he))
  have hm := (term_mono (show 2*s ≤ z by omega)).trans_lt
    ((h.first.slow_base h.prime (by omega) (by omega) h.drop).trans_le
      (Nat.mul_le_mul_left _ (term_mono hb)))
  have hh' := Nat.mul_lt_mul_of_pos_right hv (positive (by omega : 0 < s))
  rw [Nat.mul_assoc,Nat.mul_assoc (Q 2 b),quot] at hh'
  have ht' := hh'.trans_le (Nat.mul_le_mul_left _ hm.le)
  rw [Nat.mul_left_comm (Q 2 b) 2,quot] at ht'
  exact Nat.lt_of_mul_lt_mul_left ht'

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.PaidFall.pair_price
#print axioms A211384Rounding.LastFall.scale_small_base
#print axioms A211384Rounding.LastFall.scale_three
