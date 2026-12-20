import A211384Track22FiniteSquarePolynomial
import A211384Track22Row

/-!
# A persistent common divisor at a narrow binary tie
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- The narrow reset price gives a *consecutive* pair at the adjacent corners. -/
theorem Peak.return_tie_unit (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^5≤q) (hj : a z≤4*a (z-1)) :
    2∣z ∧ Q z (q-1)=Q (z-1) q+1 ∧ Q 2 z≤Q 2 q ∧
      ∀ d k, d∣z → k∣z-1 → Nat.Coprime (Q d (q-1)) (Q k q) := by
  obtain ⟨ho,hi,ht,hu⟩ := h.pack_polynomial hz hb hs hf he (.inr ⟨hq,hj⟩)
  have _ := positive (by omega : 0<z-1)
  have hh : tieGap q z=1 := Nat.le_antisymm (by
    by_contra! hf
    have := Nat.mul_le_mul_right (a (z-1)) (by omega : 4≤2*tieGap q z)
    omega) hi
  rw [hh,Nat.mul_one] at ht
  refine ⟨ho,by unfold tieGap at *;omega,ht,fun d k hd hk=>?_⟩
  have hv := tie_divisors h.pair.right.large hd hk hi
  have hp := q_pos (Nat.pos_of_dvd_of_pos hd (by omega : 0<z)) (by have := h.pair.right.large;omega : 0<q-1)
  have := Nat.gcd_pos_of_pos_left (Q k q) hp
  exact Nat.coprime_iff_gcd_eq_one.mpr (by omega)

/-- Every gcd taken against the opposite corner propagates up the divisor lattice. -/
theorem return_tie_propagate (hq : 1<q) (hz : 1<z) (he : Q z (q-1)=Q (z-1) q+1)
    (hi : i∣z-1) (hu : 0<u) :
    Nat.gcd (Q u q) (Q z (q-1)) ∣ Q u (q*i) := by
  have hd : Q i q ∣ Q (z-1) q := by
    apply Nat.dvd_of_mul_dvd_mul_right (positive (by omega : 0<q))
    rw [quot,quot]
    exact divides (Nat.mul_dvd_mul_right hi q)
  have hc := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (Q (z-1) q))
  have hc' : Nat.Coprime (Q z (q-1)) (Q i q) := by
    rw [he]
    exact hc.symm.of_dvd_right hd
  have hd' : Q u q ∣ Q u (q*i)*Q i q := by
    rw [Nat.mul_comm q i,←q_mul (Nat.pos_of_dvd_of_pos hi (by omega)) (by omega),Nat.mul_comm u i,
      q_mul hu (by omega)]
    exact Nat.dvd_mul_left ..
  exact (hc'.of_dvd_left (Nat.gcd_dvd_right (Q u q) _)).dvd_of_dvd_mul_right
    (Nat.dvd_trans (Nat.gcd_dvd_left ..) hd')

end A211384Rounding
#print axioms A211384Rounding.Peak.return_tie_unit
#print axioms A211384Rounding.return_tie_propagate
