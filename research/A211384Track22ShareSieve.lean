import A211384Track22ShareCross
import A211384Track22OffsetLSurvivor

/-!
# A failed test at the base from the shared bound for polynomially large primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option exponentiation.threshold 600001 in
theorem Peak.share_sieve (h : Peak p q z) (hz : 24≤z)
    (hm : 6*z≤v) (hb : 10000000000≤v)
    (hp : 4*v^600000≤p) (hq : 4*v^600000*3≤q)
    (hs : share p q z (a (z-1)+2)) :
    (∀ d, 0<d → ¬(test p q z).fits (proposal a z d z)) ∧ a z=a (z-1)+1 := by
  obtain ⟨t,ht,hi,hd,hr⟩ := OffsetSieve.rough (by omega : 1<6*z) hm hb
  have hv := Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.le_of_lt ht)) (Nat.le_of_lt ht)
  rw [Nat.mul_assoc 4 _ ((v^100000)^3),←Nat.pow_two,←Nat.pow_mul,←Nat.pow_mul] at hv
  have hx : 2000*z≤v^100000 := by
    have hy := Nat.mul_le_mul (by omega : 2000≤v) (by omega : z≤v)
    rw [←Nat.pow_two] at hy
    exact Nat.le_trans hy (Nat.pow_le_pow_right (by omega) (by decide))
  exact h.rough_failure hz hi ht hx
    (fun r hr' => hr r (Nat.prime_def.mpr ⟨hr'.large,hr'.factors⟩)) hd
    (Nat.le_trans hv hp) (Nat.le_trans (Nat.mul_le_mul_right _ hv) hq) hs

set_option exponentiation.threshold 600001 in
theorem Peak.share_composite (h : Peak p q z) (hz : 26≤z) (hc : ¬IsPrime z)
    (hp : 12*(max (6*z) 10000000000)^600000≤p) (hl : p≤q)
    (hs : share p q z (a (z-1)+2)) :
    ∃ i, 26 ≤ i ∧ i < p*q*z ∧ ¬IsPrime i ∧
      (∀ d, 0<d → ¬(test p q z).fits (proposal a i d z)) ∧ a i=a (i-1)+1 := by
  have ha := h.pair.left.large
  have hb := h.pair.right.large
  have hv := Nat.le_mul_of_pos_right p (by omega : 0<q)
  exact ⟨z,hz,lt_index (by omega) (by omega),hc,h.share_sieve (by omega)
    (Nat.le_max_left ..) (Nat.le_max_right ..) (by omega) (by omega) hs⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.share_sieve
#print axioms A211384Rounding.Peak.share_composite
