import A211384Track22FiniteRungRest

/-!
# Either a cluster above the cutoff or large contributions from small primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.rung_rest (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p)
    (hk : 0<k) (hb : RungEarly p z k b) (hl : a (z-1)^(m+1)<residual (Q p z) b^k) :
    RungPack z p k (m+1) := by
  have hv := h.high_slot (by omega) hs hf hh
  have ha := (h.step_resets (by omega) (by omega) hs hf).2.1
  have hq := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
  have hw := rung_rest_limit h.pair.left (by omega) ha hb
  refine h.before.rung_sub_pack (l:=rungRest p z k) (Finset.filter_subset _ _)
    h.pair.left hz hn hv.2.1 (by decide : 0<1) ?_ hp ?_ hk hl
  · intro i hi
    rw [Nat.mul_one]
    exact (Finset.mem_filter.mp hi).2
  simpa only [Nat.one_mul] using hw

theorem Peak.rung_rest_small (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p)
    (hk : 0<k) (hb : RungEarly p z k b) (hb' : 0<b)
    (hm : 9*multiplier (p*q*z)^2*b≤a (z-1)^2) :
    RungPack z p k k := by
  have hv := (h.rung_product hz hs hf hh hp).2.1
  have ht : a (z-1)*b<Q p z := by
    apply Nat.lt_of_mul_lt_mul_left (a:=9*multiplier (p*q*z)^2)
    apply Nat.lt_of_le_of_lt _ hv
    rw [Nat.mul_left_comm, @Nat.pow_succ' (a (z-1)) 2]
    exact Nat.mul_le_mul_left _ hm
  have hr := Nat.le_of_dvd hb' (Nat.gcd_dvd_right (Q p z) b)
  have hu : a (z-1)<residual (Q p z) b := by
    apply Nat.lt_of_mul_lt_mul_right (a:=b)
    apply Nat.lt_of_lt_of_le ht
    exact Nat.le_trans (Nat.le_of_eq (residual_mul ..).symm) (Nat.mul_le_mul_left _ hr)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  exact h.rung_rest hz hs hf hh hp hk hb (Nat.pow_lt_pow_left hu (by omega))

end A211384Rounding
#print axioms A211384Rounding.Peak.rung_rest
#print axioms A211384Rounding.Peak.rung_rest_small
