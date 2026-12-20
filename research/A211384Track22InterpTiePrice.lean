import A211384Track22InterpTieGap
import A211384Track22InterpPackReach

/-!
# A strict bound on the predecessor difference from the jump at the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def tieGap (q z : Nat) := Q z (q-1)-Q (z-1) q

theorem Peak.tie_price (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z<q) (hm : Q 2 z*Q z q≤a q) :
    2∣z ∧ 0<tieGap q z ∧ Q 2 z*tieGap q z≤Q 2 q ∧
      2*tieGap q z*a (z-1)<a z := by
  have ho : 2∣z := Classical.byContradiction fun hn=>Nat.not_le_of_lt
    (h.pack_prime_cost hz hb hs hf he (Nat.le_of_lt hq) hn).2 hm
  have hw := ((h.strict_or_half hz hb hs hf).1.resolve_left (Nat.not_lt_of_ge he)).2.2
  have hu := (h.pack_base hz hb hs hf).2
  obtain ⟨hi,ht⟩ := tie_gap_cost h.pair.right (by omega) (by omega) (by omega) hw (by omega) hm
  refine ⟨ho,by unfold tieGap;omega,ht,?_⟩
  have hv := h.pack_fan hz hb hs hf (by omega : 1<q) (by omega : ¬2∣z-1)
    (by rw [Nat.mul_comm q];exact Nat.le_refl _) (by
      rw [Nat.mul_comm _ q];exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  apply Nat.lt_of_mul_lt_mul_left (a:=Q 2 z)
  rw [quot,←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm (Q 2 z),Nat.mul_assoc 2]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)) hv

theorem tie_divisors (hq : 1<q) (ha : d∣z) (hb : k∣z-1)
    (hg : 0<tieGap q z) :
    Nat.gcd (Q d (q-1)) (Q k q)≤tieGap q z := by
  have hd {s x y : Nat} (hh : s∣x) (hy : 0<y) : Q s y∣Q x y := by
    apply Nat.dvd_of_mul_dvd_mul_right (positive hy)
    rw [quot,quot]
    exact divides (Nat.mul_dvd_mul_right hh y)
  exact Nat.le_of_dvd hg (Nat.dvd_sub
    (Nat.dvd_trans (Nat.gcd_dvd_left ..) (hd ha (by omega)))
    (Nat.dvd_trans (Nat.gcd_dvd_right ..) (hd hb (by omega))))

end A211384Rounding
#print axioms A211384Rounding.Peak.tie_price
#print axioms A211384Rounding.tie_divisors
