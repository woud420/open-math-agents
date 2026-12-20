import A211384Track22FiniteTieBoostDescent

/-!
# Aggregate cost of upward changes at disjoint multiples in the last block
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- A list of disjoint pairs of multiples, with possibly distinct
multipliers, in the final interval below qz. -/
inductive TieRange (q z : Nat) : Nat → Nat → Prop
  | start : TieRange q z (q*(z-1)) 0
  | step {u t k x y : Nat} : TieRange q z u t → u≤k*x → x≤y → q≤y → k*y<q*z →
      TieRange q z (k*y) (t+(Q k y-Q k x))

theorem TieRange.cost (h : TieRange q z u t) :
    t*a q + a (q*(z-1)) ≤ a u := by
  induction h with
  | start => simp
  | @step u t k x y _ hu hl hr _ ih =>
    have ht := Nat.le_trans ih (term_mono hu)
    have hi := term_mono (Nat.mul_le_mul_left k hl)
    have hh := Nat.mul_le_mul_left (Q k x) (term_mono hl)
    rw [quot] at hh
    have hv := Nat.mul_le_mul_left (Q k y-Q k x) (term_mono hr)
    rw [Nat.sub_mul _ _ (a y),quot] at hv
    rw [Nat.add_mul]
    omega

theorem TieRange.last (h : TieRange q z u t) (hq : 0<q) (hz : 1<z) : u<q*z := by
  cases h with
  | start => exact Nat.mul_lt_mul_of_pos_left (by omega) hq
  | step _ _ _ _ ht => exact ht

theorem Peak.tie_variation (h : Peak 2 q z) (hz : 26≤z) (hc : 0<c)
    (hs : (test 2 q z).oneSided c) (hf : (test 2 q z).fits c)
    (he : Q 2 (z-1)≤Q 2 z)
    (ht : TieRange q z u t) : Q 2 z*t < Q 2 q := by
  have hq := h.pair.right.large
  have hp := ht.last (by omega) (by omega)
  have hv := term_mono (by omega : u≤q*z-1)
  have hh := ht.cost
  have hw := ((h.strict_or_half hz hc hs hf).1.resolve_left (Nat.not_lt_of_ge he)).2.2
  have hl : t*a q ≤ interior q z := by unfold interior;omega
  apply Nat.lt_of_mul_lt_mul_right (a:=a q)
  rw [Nat.mul_assoc,quot]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hl) hw

end A211384Rounding
#print axioms A211384Rounding.TieRange.cost
#print axioms A211384Rounding.TieRange.last
#print axioms A211384Rounding.Peak.tie_variation
