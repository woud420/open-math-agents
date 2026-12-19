import A211384Track22SpanPrimeBack

/-!
# Two forbidden residue classes at the opposite prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def OutsideRows (p q z : Nat) :=
  Q p q < Q p z ∧
  (Q p z < a q+a p → 3≤q →
    (∀ x d, 1<x → q-1=d*x → (p≠2 ∨ ¬2∣d) → Q p x<Q p z) ∧
    ∀ d, (p≠2 ∨ ¬2∣d) → q≠d*z+1 ∧ (p<z → q≠d*(z-1)+1))

theorem Peak.outside_rows (h : Peak p q z) (hc : ¬IsPrime z) (hz : 3≤z)
    (ho : p≠2 ∨ ¬2∣z) (hb : 0<b) (hs : (test p q z).oneSided b)
    (hf : (test p q z).fits b) : OutsideRows p q z := by
  have hv := h.crossing hz
  have he := (hv.ridge_reset hb hs hf).2.1
  refine ⟨h.prime_low hc ho he,fun ht hq =>
    ⟨fun _ _ => h.predecessor_low hc ho he hq ht,fun d hd =>
      ⟨h.no_prime_successor hc ho he hq ht hd,fun hp hh=>?_⟩⟩⟩
  have h₁ := h.predecessor_low hc ho he hq ht (by omega : 1<z-1)
    (by omega : q-1=d*(z-1)) hd
  exact Nat.not_lt_of_ge ((hv.ridge_below hb hs hf).1 hp) h₁

theorem Peak.outside_large (h : Peak p q z) (hc : ¬IsPrime z) (hz : 3≤z)
    (ho : p≠2 ∨ ¬2∣z) (hb : 0<b) (hs : (test p q z).oneSided b)
    (hf : (test p q z).fits b) (hl : p*z≤q) (hd : p≠2 ∨ ¬2∣d) :
    q≠d*z+1 ∧ (p<z → q≠d*(z-1)+1) := by
  have hp := h.pair.left.large
  have hi := lt_index hp (by omega : 0<z)
  have hu := positive (by omega : 0<p)
  have hh := Nat.le_mul_of_pos_right (Q p z) (positive (by omega : 0<z))
  rw [quot] at hh
  have ht := term_mono hl
  exact ((h.outside_rows hc hz ho hb hs hf).2 (by omega) (by omega)).2 d hd

end A211384Rounding
#print axioms A211384Rounding.Peak.outside_rows
#print axioms A211384Rounding.Peak.outside_large
