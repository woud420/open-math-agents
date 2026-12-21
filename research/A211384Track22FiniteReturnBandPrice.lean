import A211384Track22FiniteReturnBandCount

/-!
# A low center at each exterior prime deletion combined with a cluster for the inner chain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

open private packExtras pack_charge from A211384Track22FiniteSquareCharge

theorem Peak.return_band_cost (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z<q) (he : s*x=z) (hl : s=z.minFac) (ho : ¬2∣z) (hw : z≤2^(t+j)*(s-1))
    (hh : ReturnOctave z u m) (hc : 2^j*u^2≤z) :
    Q z q^m ≤ Q 2 z^((x.primeFactors.erase s).card*m+(m+1)*j)*
      packCeiling z^((Nat.log 2 s*(x.primeFactors.erase s).card+t)*m) := by
  have ht : Nat.Prime s := by rw [hl];exact Nat.minFac_prime (by omega)
  have hi := ht.two_le
  have hx : 0<x := Nat.pos_of_mul_pos_left (by omega : 0<s*x)
  have hlr (r : Nat) (hr : r∈x.primeFactors) : s≤r := by
    obtain ⟨hr',hd,_⟩ := Nat.mem_primeFactors.mp hr
    rw [hl]
    apply Nat.minFac_le_of_dvd hr'.two_le
    exact Nat.dvd_trans hd (by rw [←he];exact Nat.dvd_mul_left ..)
  obtain ⟨ha,_,hd⟩ := h.step_resets (by omega) hb hs hf
  have hu := pack_charge hx (prime_iff.mpr ht) h.pair.right
    (by rwa [he]) (by rwa [he])
  rw [he] at hu
  have aux (r : Nat) (hr : r∈x.primeFactors.erase s) :
      0<Q s (q*(x/r)) ∧ Q s (q*(x/r))≤Q 2 z*packCeiling z^Nat.log 2 s := by
    obtain ⟨hne,hw⟩ := Finset.mem_erase.mp hr
    obtain ⟨_,hdv,_⟩ := Nat.mem_primeFactors.mp hw
    have hv := Nat.pos_of_mul_pos_left (by rw [Nat.mul_div_cancel' hdv];exact hx : 0<r*(x/r))
    exact ⟨q_pos (by omega) (Nat.mul_pos (by omega) hv),
      h.return_log_mix_ratio hz hb hs hf hq ht.one_lt (by have := hlr r hw;omega : s<r) hv
        (by rw [Nat.mul_left_comm,Nat.mul_div_cancel' hdv,he]) ho⟩
  have hp : 0<packExtras q s x := Finset.prod_pos fun r hr => (aux r hr).1
  have hk := Finset.prod_le_prod (fun r _ => Nat.zero_le (Q s (q*(x/r))))
    (fun r hr => (aux r hr).2)
  rw [Finset.prod_const,Nat.mul_pow,←Nat.pow_mul] at hk
  have hr := Nat.le_of_dvd (Nat.mul_pos hp (positive (Nat.mul_pos (by omega) hx))) hu
  have hm := h.pack_chain_from hz hb hs hf hq hi (y:=q*x)
    (by rw [Nat.mul_left_comm,he]) (Nat.le_mul_of_pos_left q (Nat.two_pow_pos j)) (by
      refine Nat.le_trans (Nat.mul_le_mul_left _ hw) (Nat.le_of_eq ?_)
      rw [Nat.pow_add]
      ring : q*z≤2^t*(s-1)*(2^j*q))
  have hc' := h.return_octave_growth hh (by omega : 1<q) (k:=j)
    (by exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left q hc))
  have hm' := Nat.pow_le_pow_left hm m
  rw [Nat.mul_pow,←Nat.pow_mul] at hm'
  have hy := Nat.mul_le_mul (Nat.pow_le_pow_left hk m) (Nat.le_trans hm' (Nat.mul_le_mul_left _ hc'))
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=m) (positive (by omega : 0<q)))
  rw [←Nat.mul_pow,quot,Nat.mul_comm z q]
  apply Nat.le_trans (Nat.pow_le_pow_left hr m)
  rw [Nat.mul_pow]
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at hy
  refine Nat.le_trans hy (Nat.le_of_eq ?_)
  rw [Nat.add_mul _ t m,Nat.pow_add,Nat.pow_add]
  ring

end A211384Rounding
#print axioms A211384Rounding.Peak.return_band_cost
