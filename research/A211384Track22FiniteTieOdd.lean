import A211384Track22FinitePackPower
import A211384Track22InterpPackPredecessor

/-!
# A power bound for the odd prime under exact equality
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem pack_height_odd (ho : ¬2∣z) :
    packHeight z≤Nat.log 2 z*z.primeFactors.card := by
  rw [packHeight,Nat.mul_comm,←smul_eq_mul,←Finset.sum_const]
  apply Finset.sum_le_sum
  intro r hr
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
  have hm : 3≤r := Nat.lt_of_le_of_ne hp.two_le fun hh=>ho (hh ▸ hd)
  apply (pack_steps_iff hp.two_le).mpr
  have hh := Nat.lt_pow_succ_log_self (by decide : 1<2) z
  rw [Nat.pow_succ] at hh
  exact Nat.le_trans (by omega : z-1≤2^Nat.log 2 z*2)
    (Nat.mul_le_mul_left _ (by omega))

theorem Peak.pack_power_tie (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hl : Q 2 q<Q 2 z) (hq : z<q) :
    a q<Q 2 z*packCeiling z^packHeight z := by
  have hh := ((h.strict_or_half hz hb hs hf).1.resolve_left (Nat.not_lt_of_ge he)).2.2
  have hw := A211384Rounding.pack_prime_cost h.pair.right (by omega) (by omega) (Nat.le_of_lt hq) hl hh
  exact Nat.lt_of_lt_of_le hw.2 (Nat.mul_le_mul_left _ (h.pack_power hz hb hs hf hq))

theorem Peak.pack_odd_power (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (ho : ¬2∣z) (hq : z<q) :
    a q<Q 2 z*packCeiling z^packHeight z := by
  exact Nat.lt_of_lt_of_le (h.pack_prime_cost hz hb hs hf he (Nat.le_of_lt hq) ho).2
    (Nat.mul_le_mul_left _ (h.pack_power hz hb hs hf hq))

end A211384Rounding
#print axioms A211384Rounding.pack_height_odd
#print axioms A211384Rounding.Peak.pack_power_tie
#print axioms A211384Rounding.Peak.pack_odd_power
