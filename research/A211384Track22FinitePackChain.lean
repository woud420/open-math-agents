import A211384Track22InterpPackReach
import A211384Track22FinitePackBox

/-!
# A doubling path from the odd prime to any deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Peak.pack_fan_le (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hi : 1 < i) (ho : ¬2∣d) (hl : q*(z-1)≤d*i) (hu : d*i<q*z) :
    Q 2 i≤packCeiling z := by
  have hp := positive (by omega : 0<z-1)
  apply (Nat.le_div_iff_mul_le (by omega : 0<2*a (z-1))).mpr
  have ht := h.pack_fan hz hb hs hf hi ho hl hu
  rw [Nat.mul_left_comm,←Nat.mul_assoc]
  omega

theorem Peak.pack_chain (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z<q) (hm : 2≤m) (hy : m*y≤q*z)
    (ht : z-1≤2^t*(m-1)) : a y≤packCeiling z^t*a q := by
  have hp : 0<packCeiling z := Nat.lt_of_lt_of_le (q_pos (by decide) (by decide))
    (h.pack_ceiling hz hb hs hf (by decide : 1<2) (by omega))
  have bound {m y t : Nat} (he : z≤m) (hy' : m*y≤q*z) :
      a y≤packCeiling z^t*a q := by
    have hy'' := Nat.le_of_mul_le_mul_left
      (Nat.le_trans (Nat.mul_le_mul_right y he) (by rwa [Nat.mul_comm z])) (by omega : 0<z)
    exact Nat.le_trans (term_mono hy'') (Nat.le_mul_of_pos_left _ (Nat.pow_pos hp))
  induction t generalizing m y with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at ht
    exact bound (by omega) hy
  | succ t ih =>
    by_cases hh : z≤m
    · exact bound hh hy
    obtain ⟨d,i,hd,hu,hd',hl,hi,hv⟩ := pack_reach_next (by omega) hq hm hy
    by_cases hy' : y≤q
    · exact Nat.le_trans (term_mono hy') (Nat.le_mul_of_pos_left _ (Nat.pow_pos hp))
    have hx : 1 < i := by omega
    have hw : a i≤packCeiling z^t*a q := by
      rcases hd' with he|he
      · exact Nat.le_trans (term_mono he) (Nat.le_mul_of_pos_left _ (Nat.pow_pos hp))
      apply ih hd (Nat.le_of_lt hi)
      rwa [he,←Nat.mul_assoc,←Nat.pow_succ]
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans (term_mono hv) (by
      rw [←quot 2 i]
      exact Nat.mul_le_mul (h.pack_fan_le hz hb hs hf hx hu hl hi) hw)

end A211384Rounding
#print axioms A211384Rounding.Peak.pack_fan_le
#print axioms A211384Rounding.Peak.pack_chain
