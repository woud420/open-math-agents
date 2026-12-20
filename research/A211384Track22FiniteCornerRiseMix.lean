import A211384Track22OriginCornerRiseCross
import A211384Track22FiniteCornerRiseSquare

/-!
# All pairs of side primes with only prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def riseMix (p q z : Nat) :=
  ((primeRows z) ×ˢ (primeRows z)).lcm (fun v=>riseCross p q v.1 v.2)

theorem rise_mix_pos (hp : 0<p) (_hq : 0<q) (hz : 0<z) : 0<riseMix p q z := by
  let l := (primeRows z) ×ˢ (primeRows z)
  have hh : 0<∏ v∈l,riseCross p q v.1 v.2 := by
    apply Finset.prod_pos
    rintro ⟨i,j⟩ hv
    have hi := ((prime_rows_iff hz).mp (Finset.mem_product.mp hv).1).1.1
    exact Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _
      (Nat.pos_of_dvd_of_pos (residual_dvd ..) (q_pos hp hi)))
  exact Nat.pos_of_dvd_of_pos (Finset.lcm_dvd fun v hv=>Finset.dvd_prod_of_mem _ hv) hh

theorem rise_mix_cover (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z) (hc : ¬IsPrime z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) :
    RiseCover p q z (riseMix p q z) (primeRows z) := by
  have hz' := Nat.zero_lt_of_lt hz
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  constructor
  · intro i hi
    have hv := (prime_rows_iff hz').mp hi
    exact ⟨hv.1,rise_cut_large hz hc hv⟩
  rw [corner_exact hp hq hz' ha hb]
  apply Finset.lcm_dvd
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := (corner_pairs_iff hz').mp hij
  obtain ⟨u,v,hu,hv,hd⟩ := prime_cut_raw hp' hq' hi hj
  have hui := (prime_rows_iff hz').mpr hu
  have hvi := (prime_rows_iff hz').mpr hv
  have hu' : lossDiv p q u ∣ debtLCM p q (primeRows z) := Finset.dvd_lcm hui
  have hv' : lossDiv p q v ∣ debtLCM p q (primeRows z) := Finset.dvd_lcm hvi
  have hh := rise_cross_div hp' hq' hu.1.1 hv.1.1 hu.1.2.2 hv.1.2.2 hv.1.2.1 hu.1.2.1 hu' hv'
  have he : (u,v)∈((primeRows z) ×ˢ (primeRows z)) := Finset.mem_product.mpr ⟨hui,hvi⟩
  have hx : riseCross p q u v∣riseMix p q z :=
    Finset.dvd_lcm (f:=fun e : Nat × Nat =>riseCross p q e.1 e.2) he
  exact Nat.dvd_trans hd (Nat.dvd_trans hh (Nat.mul_dvd_mul_right hx _))

theorem Peak.rise_mix (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2)) (hc : ¬Nat.Prime z) :
    slots p q z<riseMix p q z*riseRepeat p q (primeRows z)*risePaid p q z (primeRows z) := by
  obtain ⟨_,ha,hb⟩ := h.step_resets (by omega) (by omega) hs hf
  exact h.rise_limit (rise_mix_cover h.pair.left h.pair.right h.base
    (fun hh=>hc (prime_iff.mp hh)) ha hb) (rise_mix_pos (Nat.zero_lt_of_lt h.pair.left.large)
      (Nat.zero_lt_of_lt h.pair.right.large) (by omega))

end A211384Rounding
#print axioms A211384Rounding.rise_mix_pos
#print axioms A211384Rounding.rise_mix_cover
#print axioms A211384Rounding.Peak.rise_mix
