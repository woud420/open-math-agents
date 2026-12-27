import A211384Track22RecoverPriorHeight

/-!
# Square root terms exceed a product indexed by all distinct prime divisors
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter Finset

theorem prior_root_core (hz : 1 < z)
    (hi : i=Nat.log 2 (Nat.sqrt z)) (hj : j=Nat.log 2 i+1)
    (hl : 12 ≤ j) (hh : 2^(i^2) < a (Nat.sqrt z)^32)
    (he : 1152*b ≤ j) :
    z^(b*#z.primeFactors) < a (Nat.sqrt z) := by
  have hp : 0 < i := by
    by_contra! hx
    rw [show i=0 by omega,Nat.log_zero_right] at hj
    omega
  have hw : 2^(j-1) ≤ i := by
    rw [hj,Nat.add_sub_cancel];exact Nat.pow_log_le_self _ hp.ne'
  have hu : z < 2^(3*i) := by
    have hs : Nat.sqrt z < 2^(i+1) := by
      rw [hi];exact Nat.lt_pow_succ_log_self (by decide) _
    have hv : 2 ≤ i := le_trans (show 2^1 ≤ 2^(j-1) from
      Nat.pow_le_pow_right (by decide) (by omega)) hw
    apply lt_of_lt_of_le (Nat.lt_succ_sqrt z) (le_trans (Nat.mul_self_le_mul_self hs) _)
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc := fourth_count (by omega) hu hl hw
  have hb : 96*(b*#z.primeFactors) ≤ i := by
    have ht := (Nat.mul_le_mul_right #z.primeFactors he).trans hc
    rw [Nat.mul_assoc] at ht
    omega
  apply (Nat.pow_lt_pow_iff_left (by decide : 32 ≠ 0)).mp
  have hw' := Nat.pow_le_pow_left (Nat.pow_le_pow_left hu.le (b*#z.primeFactors)) 32
  apply lt_of_le_of_lt hw'
  rw [←Nat.pow_mul,←Nat.pow_mul 2]
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (by
    rw [show 3*i*(b*#z.primeFactors*32)=i*(96*(b*#z.primeFactors)) by ring,sq]
    exact Nat.mul_le_mul_left _ hb)) hh

theorem prior_root (b : ℕ) :
    ∀ᶠ z : ℕ in atTop, ∀ n, Prior n → z ≤ n →
      z^(b*#z.primeFactors) < a (Nat.sqrt z) := by
  obtain ⟨w,hw⟩ := eventually_atTop.mp prior_bit_length
  let v := 2^(2^(1152*b+12))+w
  filter_upwards [eventually_ge_atTop (v*v+2)] with z hz
  intro n h hn
  have hv := Nat.le_sqrt.mpr (by omega : v*v ≤ z)
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((Nat.le_add_right _ w).trans hv)
  have hh := Nat.le_log_of_pow_le (by decide : 1 < 2) hl
  have ht := (Nat.le_add_left w _).trans hv
  exact prior_root_core (by omega : 1 < z) rfl rfl (by omega)
    (hw _ ht n h ((Nat.sqrt_lt_self (by omega : 1 < z)).le.trans hn)) (by omega)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.prior_root_core
#print axioms A211384Rounding.LastFall.prior_root
