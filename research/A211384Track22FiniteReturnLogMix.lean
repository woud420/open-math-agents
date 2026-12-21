import A211384Track22FiniteReturnLogFourth
import A211384Track22FiniteTieBoostChain

/-!
# Saving one tripling for each odd deletion by projection
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_log_mix_ratio (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z<q) (ht : 1<s) (hr : s<r) (hu : 0<u) (he : r*(s*u)=z)
    (ho : ¬2∣z) : Q s (q*u)≤Q 2 z*packCeiling z^Nat.log 2 s := by
  have hx := Nat.lt_pow_succ_log_self (by decide : 1<2) s
  have hi : s*r≤2^(Nat.log 2 s+1)*(r-1) := by
    have hw := Nat.mul_le_mul_right (r-1) hx
    rw [Nat.succ_mul,Nat.mul_sub,Nat.mul_one] at hw
    change _ + _ ≤ 2^(Nat.log 2 s+1)*(r-1) at hw
    omega
  have hm := h.tie_projection hu (by
      exact Nat.lt_of_lt_of_le (Nat.lt_trans ht hr) (Nat.le_mul_of_pos_right _ (by omega)) : 1<r*s)
    (fun hh=>ho (by rw [←he,←Nat.mul_assoc];exact Nat.dvd_trans hh (Nat.dvd_mul_right ..)))
    (by rw [Nat.mul_assoc,he])
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos (by omega : 0<q) hu))
  rw [quot,Nat.mul_comm (Q 2 z),Nat.mul_assoc]
  have hv := Nat.mul_le_mul_right (a (q*u)) hm
  rw [quot] at hv
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ hv)
  apply h.pack_chain_from hz hb hs hf hq (by omega : 2≤r)
  · rw [←he];exact Nat.le_of_eq (by ac_rfl)
  · have := Nat.le_mul_of_pos_right q hu
    omega
  · rw [←he,show q*(r*(s*u))=s*r*(q*u) by ac_rfl]
    refine Nat.le_trans (Nat.mul_le_mul_right _ hi) (Nat.le_of_eq ?_)
    rw [Nat.pow_succ]
    ring

end A211384Rounding
#print axioms A211384Rounding.Peak.return_log_mix_ratio
