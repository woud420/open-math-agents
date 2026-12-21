import A211384Track22FiniteReturnOctaveCubic
import A211384Track22InterpTiePrice

/-!
# The cubic predecessor restriction for least prime two or three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_octave_card (hz : z≠1) (hz' : z≠0) (he : s*x=z) (hr : s=z.minFac) :
    (x.primeFactors.erase s).card+1=z.primeFactors.card := by
  have hp : Nat.Prime s := by rw [hr];exact Nat.minFac_prime hz
  have hd : s∈z.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp,by rw [hr];exact Nat.minFac_dvd _,hz'⟩
  rw [←Finset.card_erase_add_one hd,←he,Nat.primeFactors_mul hp.ne_zero
    (Nat.pos_of_mul_pos_left (by omega : 0<s*x)).ne',hp.primeFactors,Finset.erase_union_distrib]
  simp

theorem Peak.return_cubic_grid (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^3≤q) (hd : 1<d) (hl : d≤z) (hu : z.minFac≤3)
    (hm : 22≤z.primeFactors.card ∨ 8*z.primeFactors.card+1≤Nat.log 2 z) :
    Q 2 d*Q z q≤a q := by
  have he := Nat.mul_div_cancel' (Nat.minFac_dvd z)
  exact h.return_octave_large hz hb hs hf hq hd hl he rfl hu
    (by have := return_octave_card (by omega : z≠1) (by omega) he rfl;omega)

theorem Peak.return_tie_cubic (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^3≤q) (hu : z.minFac≤3)
    (hm : 22≤z.primeFactors.card ∨ 8*z.primeFactors.card+1≤Nat.log 2 z) :
    2∣z ∧ 0<tieGap q z ∧ Q 2 z*tieGap q z≤Q 2 q ∧
      2*tieGap q z*a (z-1)<a z := by
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<3)) hq
  exact h.tie_price hz hb hs hf he hr
    (h.return_cubic_grid hz hb hs hf hq (by omega) le_rfl hu hm)

theorem Peak.return_strict_cubic_three (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^3≤q) (hu : z.minFac=3) (hl : 2^169≤z) :
    Q 2 z<Q 2 (z-1) := by
  apply Nat.lt_of_not_ge
  intro he
  have hw := Nat.le_log_of_pow_le (by decide : 1<2) hl
  have hd := (h.return_tie_cubic hz hb hs hf he hq hu.le (by omega)).1
  have := Nat.minFac_le_of_dvd (by decide : 2≤2) hd
  omega

end A211384Rounding
#print axioms A211384Rounding.return_octave_card
#print axioms A211384Rounding.Peak.return_cubic_grid
#print axioms A211384Rounding.Peak.return_tie_cubic
#print axioms A211384Rounding.Peak.return_strict_cubic_three
