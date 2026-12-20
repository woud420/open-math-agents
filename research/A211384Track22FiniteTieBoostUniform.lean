import A211384Track22FiniteTieBoostHalf

/-!
# An absolute cubic bound on the entire prefix at a peak with many projections
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.tie_uniform (h : Peak 2 q z) (hz : 26≤z) (hc : 0<c)
    (hs : (test 2 q z).oneSided c) (hf : (test 2 q z).fits c) (hq : z<q)
    (hw : TieFlight b k u) (hb : 0<b)
    (hr : 3≤r) (ho : ¬2∣r) (he : z=r*u) (hk : 4*(3*Nat.log 2 z-1)≤2^k+1)
    (hd : d≤2*(q*b)) (hl : 1<d) : Q 2 d ≤ Q 2 z^3 := by
  have ht := Nat.log_mono_right (b:=2) hz
  rw [show Nat.log 2 26=4 by decide] at ht
  have hkp : 0<k := by by_contra! hh;rw [show k=0 by omega] at hk;norm_num at hk;omega
  have hl' := Nat.le_trans (show z-1≤q by omega) (Nat.le_trans
    (Nat.le_mul_of_pos_right q hb) (Nat.le_mul_of_pos_left _ (by decide : 0<2)))
  have hv := h.tie_amplify hw hb hr ho he hl' (by omega) hkp
  have hu := h.tie_amplify hw hb hr ho he hd hl hkp
  have hp := q_pos (by decide : 0<2) (by omega : 0<z)
  have hi := h.tie_weight hz hc hs hf hq
  have hh := Nat.mul_le_mul_left ((Q 2 z^2)^(2^k)) hi
  rcases Nat.le_total (Q 2 d) (Q 2 (z-1)) with ha|ha
  · exact Nat.le_trans ha (tie_remove_weight (q_pos (by decide) (by omega)) hp hk (by omega)
      (Nat.le_trans hv hh))
  refine tie_remove_weight (q_pos (by decide) (by omega)) hp hk (by omega)
    (Nat.le_trans hu (Nat.le_trans hh ?_))
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ha) _)

end A211384Rounding
#print axioms A211384Rounding.Peak.tie_uniform
