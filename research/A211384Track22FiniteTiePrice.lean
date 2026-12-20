import A211384Track22InterpTiePrice
import A211384Track22FiniteTieDescent

/-!
# Descent from an integral obstruction at the two predecessor quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.tie_remainder (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z<q)
    (hm : Q 2 z*packCeiling z^packHeight z≤a q) :
    2∣z ∧ 0<tieGap q z ∧ Q 2 z*tieGap q z≤Q 2 q ∧
      2*tieGap q z*a (z-1)<a z := by
  exact h.tie_price hz hb hs hf he hq
    (Nat.le_trans (Nat.mul_le_mul_left _ (h.pack_power hz hb hs hf hq)) hm)

theorem Peak.earlier_tie_divisor (h : Peak 2 q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) (hq : z<q)
    (hm : Q 2 z*packCeiling z^packHeight z≤a q)
    (ha : d∣z) (hb : k∣z-1)
    (hu : a z≤2*Nat.gcd (Q d (q-1)) (Q k q)*a (z-1)) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent hz hc
  intro hf
  obtain ⟨_,hi,_,ht⟩ := h.tie_remainder hz (by omega) hs hf he hq hm
  have hv := tie_divisors h.pair.right.large ha hb hi
  exact Nat.not_le_of_lt ht (Nat.le_trans hu
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hv)))

theorem Peak.tie_unit (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z<q)
    (hm : Q 2 z*packCeiling z^packHeight z≤a q)
    (hj : a z≤4*a (z-1) ∨ Q 2 q<2*Q 2 z) :
    Q z (q-1)=Q (z-1) q+1 ∧
    ∀ d k, d∣z → k∣z-1 → Nat.Coprime (Q d (q-1)) (Q k q) := by
  obtain ⟨_,hi,ht,hu⟩ := h.tie_remainder hz hb hs hf he hq hm
  have hh : tieGap q z≤1 := by
    apply Nat.le_of_not_lt
    intro hn
    have := Nat.mul_le_mul_right (a (z-1)) (by omega : 4≤2*tieGap q z)
    have := Nat.mul_le_mul_left (Q 2 z) hn
    rw [Nat.mul_comm _ 2] at this
    omega
  refine ⟨by unfold tieGap at *;omega,fun d k ha hb=>?_⟩
  have hv := tie_divisors h.pair.right.large ha hb hi
  have hd := Nat.pos_of_dvd_of_pos ha (by omega : 0<z)
  have := Nat.gcd_pos_of_pos_left (Q k q) (q_pos hd (by omega : 0<q-1))
  rw [Nat.Coprime]
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.tie_remainder
#print axioms A211384Rounding.Peak.earlier_tie_divisor
#print axioms A211384Rounding.Peak.tie_unit
