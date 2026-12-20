import A211384Track22FinitePackPower

/-!
# Bounding a quotient between two deletions

Double along the odd multiples that land in the final block, stopping
at a supplied multiple of q. The number of steps now depends on the
ratio between the deletions.
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.pack_chain_from (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z<q) (hm : 2≤m) (hy : m*y≤q*z) (hu : q≤u)
    (ht : q*z≤2^t*(m-1)*u) : a y≤packCeiling z^t*a u := by
  have hp : 0<packCeiling z := Nat.lt_of_lt_of_le (q_pos (by decide) (by decide))
    (h.pack_ceiling hz hb hs hf (by decide : 1<2) (by omega))
  have bound {y t : Nat} (he : y≤u) : a y≤packCeiling z^t*a u :=
    Nat.le_trans (term_mono he) (Nat.le_mul_of_pos_left _ (Nat.pow_pos hp))
  induction t generalizing m y with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at ht
    apply bound
    exact Nat.le_of_mul_le_mul_left
      (Nat.le_trans hy (Nat.le_trans ht (Nat.mul_le_mul_right _ (by omega : m-1≤m))))
      (by omega)
  | succ t ih =>
    by_cases hy' : y≤u
    · exact bound hy'
    obtain ⟨d,i,hd,ho,hd',hl,hi,hv⟩ := pack_reach_next (by omega) hq hm hy
    have hx : 1 < i := by omega
    have hw : a i≤packCeiling z^t*a u := by
      rcases hd' with he|he
      · exact bound (by omega)
      apply ih hd (Nat.le_of_lt hi)
      rwa [he,←Nat.mul_assoc,←Nat.pow_succ]
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans (term_mono hv) (by
      rw [←quot 2 i]
      exact Nat.mul_le_mul (h.pack_fan_le hz hb hs hf hx ho hl hi) hw)

theorem Peak.pack_ratio (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z<q) (ht : 1<s) (hr : s<r) (hu : 0<u) (he : r*(s*u)=z) :
    Q s (q*u)≤packCeiling z^(Nat.log 2 s+1) := by
  have hx := Nat.lt_pow_succ_log_self (by decide : 1<2) s
  have hi : s*r≤2^(Nat.log 2 s+1)*(r-1) := by
    have hw := Nat.mul_le_mul_right (r-1) hx
    rw [Nat.succ_mul,Nat.mul_sub,Nat.mul_one] at hw
    change _ + _ ≤ 2^(Nat.log 2 s+1)*(r-1) at hw
    omega
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos (by omega : 0<q) hu))
  rw [quot]
  apply h.pack_chain_from hz hb hs hf hq (by omega : 2≤r)
  · rw [←he];exact Nat.le_of_eq (by ac_rfl)
  · exact Nat.le_mul_of_pos_right _ hu
  · rw [←he,show q*(r*(s*u))=s*r*(q*u) by ac_rfl]
    exact Nat.mul_le_mul_right _ hi

end A211384Rounding
#print axioms A211384Rounding.Peak.pack_chain_from
#print axioms A211384Rounding.Peak.pack_ratio
