import A211384Track22FiniteSquareCharge
import A211384Track22FinitePackPrice
import A211384Track22InterpTiePrice
import A211384Track22Dyadic

/-!
# A polynomial cutoff for the exact half case

For jumps at most 2 Q₂(z) times the preceding value the cutoff
q ≥ z⁷ suffices to force an even base and a strict restriction on
the two integer predecessor quotients. With a jump at most four
the cutoff falls to z⁵.
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

private theorem Peak.log_growth (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z<q) (hk : z^(k+1)≤q) (ht : 0<k) :
    Q 2 z^(k*Nat.log 2 z-1)≤a q := by
  have hp := (h.pack_base hz hb hs hf).2
  have hl := Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^1≤z)
  have hn := Nat.mul_pos ht hl
  have hi := Nat.mul_le_mul_right z (Nat.pow_le_pow_left
    (Nat.pow_log_le_self 2 (by omega : z≠0)) k)
  rw [←Nat.pow_mul,Nat.mul_comm (Nat.log 2 z),←Nat.pow_succ,Nat.succ_eq_add_one] at hi
  have ht' : 2^(k*Nat.log 2 z-1)*((1+1)*z)≤q+z := by
    rw [←Nat.mul_assoc,←Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hn]
    omega
  have hx := Nat.mul_lt_mul_of_pos_right (by decide : 1<2) (by omega : 0<q)
  have hy := Nat.le_mul_of_pos_right (2*q) (by omega : 0<z)
  have he := h.before.repeat_odd (by omega : 1<z) (by decide : 0<1)
    (by decide) ht' (by omega)
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (positive (by omega))) he

theorem Peak.pack_seventh (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^7≤q) (hj : a z≤2*Q 2 z*a (z-1)) : Q 2 z*Q z q≤a q := by
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa only [Nat.pow_one] using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<7)) hq
  have hk := h.log_growth hz hb hs hf hr (k:=6) hq (by decide)
  have ht := pack_ceiling_price hz (by decide : 0<1) (by rw [Nat.one_mul];exact hj :
    1*a z≤2*Q 2 z*a (z-1))
  rw [←Nat.mul_assoc,Nat.mul_comm _ 2,Nat.mul_assoc 2 (Q 2 z),←Nat.pow_two] at ht
  have hi := Nat.pow_le_pow_left (by omega : packCeiling z≤Q 2 z^2) (3*Nat.log 2 z-1)
  rw [←Nat.pow_mul] at hi
  have hu := Nat.mul_le_mul_left (Q 2 z) (Nat.le_trans (h.pack_log hz hb hs hf hr) hi)
  rw [←Nat.pow_succ'] at hu
  have hl := Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^1≤z)
  exact Nat.le_trans hu (by rwa [Nat.succ_eq_add_one,show 2*(3*Nat.log 2 z-1)+1=6*Nat.log 2 z-1 by omega])

theorem Peak.pack_fifth (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^5≤q) (hj : a z≤4*a (z-1)) : Q 2 z*Q z q≤a q := by
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa only [Nat.pow_one] using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<5)) hq
  have hk := h.log_growth hz hb hs hf hr (k:=4) hq (by decide)
  have ht := pack_ceiling_price hz (by decide : 0<1) (by rw [Nat.one_mul];exact hj :
    1*a z≤4*a (z-1))
  rw [Nat.mul_comm _ 4] at ht
  have hp := (h.pack_base hz hb hs hf).2
  have hi := Nat.pow_le_pow_left (by omega : packCeiling z≤2*Q 2 z) (3*Nat.log 2 z-1)
  rw [Nat.mul_pow] at hi
  have hl := Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^4≤z)
  have hd := Nat.pow_le_pow_left (by omega : 2^5≤Q 2 z) (Nat.log 2 z-1)
  rw [←Nat.pow_mul] at hd
  have hh := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : 3*Nat.log 2 z-1≤5*(Nat.log 2 z-1))) hd
  have hu := Nat.mul_le_mul_left (Q 2 z) (Nat.le_trans (h.pack_log hz hb hs hf hr)
    (Nat.le_trans hi (Nat.mul_le_mul_right _ hh)))
  rw [←Nat.pow_add,←Nat.pow_succ'] at hu
  exact Nat.le_trans hu (by rwa [Nat.succ_eq_add_one,show Nat.log 2 z-1+(3*Nat.log 2 z-1)+1=4*Nat.log 2 z-1 by omega])

theorem Peak.pack_polynomial (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z)
    (hj : (z^7≤q ∧ a z≤2*Q 2 z*a (z-1)) ∨ (z^5≤q ∧ a z≤4*a (z-1))) :
    2∣z ∧ 0<tieGap q z ∧ Q 2 z*tieGap q z≤Q 2 q ∧
      2*tieGap q z*a (z-1)<a z := by
  have hq : z^5≤q := hj.elim (fun hh=>Nat.le_trans
    (Nat.pow_le_pow_right (by omega) (by decide : 5≤7)) hh.1) And.left
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa only [Nat.pow_one] using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<5)) hq
  apply h.tie_price hz hb hs hf he hr
  rcases hj with ⟨ha,hd⟩|⟨ha,hd⟩
  · exact h.pack_seventh hz hb hs hf ha hd
  exact h.pack_fifth hz hb hs hf ha hd

end A211384Rounding
#print axioms A211384Rounding.Peak.pack_seventh
#print axioms A211384Rounding.Peak.pack_fifth
#print axioms A211384Rounding.Peak.pack_polynomial
