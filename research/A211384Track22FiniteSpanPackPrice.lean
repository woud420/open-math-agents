import A211384Track22FiniteSpanPackStop

/-!
# Logarithmic exponent for the entire reset below the smaller prime
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b : Nat}

open private packExtras pack_charge from A211384Track22FiniteSquareCharge
open private flat_log_cost from A211384Track22FiniteSquareFlatCost

private theorem Peak.span_pack_extras (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : q≤z) (ht : 1<s) (hx : 0<x) (he : s*x=z)
    (hl : ∀ r ∈ x.primeFactors, s≤r) :
    0<packExtras q s x ∧ packExtras q s x≤a (2*z)^(3*Nat.log 2 x) := by
  have hq' := h.pair.right.large
  have aux (r : Nat) (hr : r∈x.primeFactors.erase s) :
      0<Q s (q*(x/r)) ∧ Q s (q*(x/r))≤a (2*z)^(Nat.log 2 s+2) := by
    obtain ⟨hi,hw⟩ := Finset.mem_erase.mp hr
    obtain ⟨_,hd,_⟩ := Nat.mem_primeFactors.mp hw
    have hu : 0<x/r := Nat.pos_of_mul_pos_left (by rw [Nat.mul_div_cancel' hd];exact hx : 0<r*(x/r))
    exact ⟨q_pos (by omega) (Nat.mul_pos (by omega) hu),
      h.span_pack_ratio hz hb hs hf hq ht (by have := hl r hw;omega : s<r) hu
        (by rw [Nat.mul_left_comm,Nat.mul_div_cancel' hd,he])⟩
  refine ⟨Finset.prod_pos (fun r hr => (aux r hr).1),?_⟩
  have hi := Finset.prod_le_prod (fun r _ => Nat.zero_le (Q s (q*(x/r))))
    (fun r hr => (aux r hr).2)
  rw [Finset.prod_const,←Nat.pow_mul] at hi
  have hp : 0<a (2*z) := positive (by omega)
  refine Nat.le_trans hi (Nat.pow_le_pow_right hp ?_)
  have hj := Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^1≤s)
  have hk := Nat.mul_le_mul (by omega : Nat.log 2 s+2≤3*Nat.log 2 s)
    (Finset.card_le_card (Finset.erase_subset s x.primeFactors))
  rw [Nat.mul_assoc] at hk
  exact Nat.le_trans hk (Nat.mul_le_mul_left 3 (flat_log_cost ht hx hl))

theorem Peak.span_pack_log (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : q≤z) :
    a (q*z)≤a (2*z)^(4*Nat.log 2 z-1) := by
  have hq' := h.pair.right.large
  let s := z.minFac
  let x := z/s
  have ht : Nat.Prime s := Nat.minFac_prime (by omega)
  have hi := ht.two_le
  have he : s*x=z := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hx : 0<x := Nat.pos_of_mul_pos_left (by omega : 0<s*x)
  have hl (r : Nat) (hr : r∈x.primeFactors) : s≤r := by
    obtain ⟨hr',hd,_⟩ := Nat.mem_primeFactors.mp hr
    apply Nat.minFac_le_of_dvd hr'.two_le
    exact Nat.dvd_trans hd (by rw [←he];exact Nat.dvd_mul_left ..)
  obtain ⟨ha,_,hd⟩ := h.step_resets (by omega) hb hs hf
  have hu := pack_charge hx (prime_iff.mpr ht) h.pair.right
    (by rwa [he]) (by rwa [he])
  rw [he] at hu
  obtain ⟨hp,hk⟩ := h.span_pack_extras hz hb hs hf hq ht.one_lt hx he hl
  have hr := Nat.le_of_dvd (Nat.mul_pos hp (positive (Nat.mul_pos (by omega) hx))) hu
  have hw := Nat.lt_pow_succ_log_self (by decide : 1<2) z
  have hm := h.span_pack_chain hz hb hs hf hq hi (y:=q*x) (t:=Nat.log 2 z+1)
    (by rw [Nat.mul_left_comm,he]) (by
      have := Nat.le_mul_of_pos_right (2^(Nat.log 2 z+1)) (by omega : 0<s-1)
      omega)
  have hy := Nat.mul_le_mul hk hm
  rw [←Nat.pow_add] at hy
  apply Nat.le_trans hr (Nat.le_trans hy (Nat.pow_le_pow_right (positive (by omega)) ?_))
  have hv := Nat.mul_le_mul hi (Nat.pow_log_le_self 2 (by omega : x≠0))
  rw [←Nat.pow_succ',he] at hv
  have := Nat.le_log_of_pow_le (by decide : 1<2) hv
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.span_pack_log
