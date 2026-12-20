import A211384Track22FiniteReturnLogOdd

/-!
# A smaller exponent in the deletion bound for every base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

open private packExtras pack_charge from A211384Track22FiniteSquareCharge

theorem Peak.return_log_price (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z<q) :
    ∃ m, 2*m+4≤5*Nat.log 2 z ∧ Q z q≤packCeiling z^m := by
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
  have aux (r : Nat) (hr : r∈x.primeFactors.erase s) :
      0<Q s (q*(x/r)) ∧ Q s (q*(x/r))≤packCeiling z^(Nat.log 2 s+1) := by
    obtain ⟨hne,hw⟩ := Finset.mem_erase.mp hr
    obtain ⟨_,hdv,_⟩ := Nat.mem_primeFactors.mp hw
    have hv := Nat.pos_of_mul_pos_left (by rw [Nat.mul_div_cancel' hdv];exact hx : 0<r*(x/r))
    exact ⟨q_pos (by omega) (Nat.mul_pos (by omega) hv),
      h.pack_ratio hz hb hs hf hq ht.one_lt (by have := hl r hw;omega : s<r) hv
        (by rw [Nat.mul_left_comm,Nat.mul_div_cancel' hdv,he])⟩
  have hp : 0<packExtras q s x := Finset.prod_pos fun r hr => (aux r hr).1
  have hk := Finset.prod_le_prod (fun r _ => Nat.zero_le (Q s (q*(x/r))))
    (fun r hr => (aux r hr).2)
  rw [Finset.prod_const,←Nat.pow_mul] at hk
  have hr := Nat.le_of_dvd (Nat.mul_pos hp (positive (Nat.mul_pos (by omega) hx))) hu
  have hw := Nat.lt_pow_succ_log_self (by decide : 1<2) z
  have hm := h.pack_chain hz hb hs hf hq hi (y:=q*x) (t:=Nat.log 2 z+1)
    (by rw [Nat.mul_left_comm,he]) (by
      have := Nat.le_mul_of_pos_right (2^(Nat.log 2 z+1)) (by omega : 0<s-1)
      omega)
  have hy := Nat.mul_le_mul hk hm
  rw [←Nat.mul_assoc,←Nat.pow_add] at hy
  refine ⟨(Nat.log 2 s+1)*(x.primeFactors.erase s).card+(Nat.log 2 z+1),?_,?_⟩
  · have := return_log_extras (Nat.le_trans (by decide : 64≤96)
      (h.pack_base hz hb hs hf).1) ht.one_lt hx he hl
    omega
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q))
  rw [quot,Nat.mul_comm z q]
  exact Nat.le_trans hr hy

end A211384Rounding
#print axioms A211384Rounding.Peak.return_log_price
