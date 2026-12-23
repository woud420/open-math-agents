import A211384Track22ActualShiftBox

/-!
# Local nondecrease at the upper endpoint with separated prime scales
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem no_terminal_fall (hp : 0 < p) (hi : 3 ≤ i)
    (hm : Q p z*modulus i ≤ a i) (hd : Q p i < Q p z) :
    Q p (i-1) ≤ Q p i := by
  by_contra! he
  have ha := crossing_limit hp hi (by omega : Q p i+1 ≤ Q p (i-1)) (by omega)
  exact ha.not_ge ((Nat.mul_le_mul_right _ hd).trans hm)

theorem separated_product (h : Prior n) (hp : 2 ≤ p) (hz : 16 ≤ z)
    (hq : 2*p ≤ q) (hn : q*z < n)
    (ht : ∀ t, p*z ≤ t → 2*t < n → a (16*p) < Q 2 t) :
    a (p*z)*a q < a (q*z) := by
  have hl := Nat.mul_le_mul_right z hq
  rw [Nat.mul_assoc] at hl
  by_cases he : 16*p ≤ q
  · have hx : 16*p ≤ p*z := by
      rw [Nat.mul_comm 16]
      exact Nat.mul_le_mul_left _ hz
    have hu : p*z*q = p*(q*z) := by rw [Nat.mul_assoc,Nat.mul_comm z]
    have hv := h.orbit_inset_threshold (b:=1) (by omega : 0 < p) hx he
      (by rw [hu];exact Nat.mul_le_mul_left _ hn.le)
      (fun t hr hs => by
        rw [Nat.one_mul]
        exact (term_mono (show 4*p ≤ 16*p by omega)).trans_lt (ht t hr hs))
    rwa [Nat.one_mul,hu,Nat.mul_div_cancel_left _ (by omega : 0 < p)] at hv
  have hg := (term_mono (show q ≤ 16*p by omega)).trans_lt (ht _ le_rfl (by omega))
  have hu := Nat.mul_lt_mul_of_pos_right hg (positive (Nat.mul_pos
    (by omega : 0 < p) (by omega : 0 < z)))
  rw [quot,Nat.mul_comm] at hu
  exact hu.trans_le (term_mono hl)

theorem separated_peak (h : Peak p q z) (hz : z.Prime) (hx : 16 ≤ z)
    (hq : 2*p ≤ q)
    (ht : ∀ t, p*z ≤ t → 2*t < p*q*z → a (16*p) < Q 2 t) :
    Q p (q*z-1) ≤ Q p (q*z) := by
  have hp := h.pair.left.large
  have hl := lt_index hp (Nat.mul_pos (by omega : 0 < q) hz.pos)
  rw [←Nat.mul_assoc] at hl
  have hh := separated_product h.before hp hx hq hl ht
  have hm := Nat.mul_le_mul_left (Q p z) (semi_mod h.pair.right (prime_iff.mpr hz))
  rw [Nat.mul_comm (a q),←Nat.mul_assoc,quot] at hm
  have := lt_index h.pair.right.large hz.pos
  exact no_terminal_fall (by omega) (by omega) (hm.trans hh.le) h.loss

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.no_terminal_fall
#print axioms A211384Rounding.LastFall.separated_product
#print axioms A211384Rounding.LastFall.separated_peak
