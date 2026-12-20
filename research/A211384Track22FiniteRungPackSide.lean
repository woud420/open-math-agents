import A211384Track22FiniteRungPack

/-!
# Increasing clusters without a multiplier restriction and a doubled count for small multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.rung_pack_side (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p)
    (ht : ∀ r∈z.primeFactors,p^k<r) (hk : 0<k)
    (hu : a (z-1)^(m+1)<Q p z^k) : RungPack z p k (m+1) := by
  have hv := h.high_slot (by omega) hs hf hh
  obtain ⟨ha,hb,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have hq := h.pair.right.large
  have hw : ∀ b, RungCover z (p*1) b → Q p z*a (1*z)∣b := by
    intro b he
    rw [Nat.mul_one] at he
    rw [Nat.one_mul,quot]
    exact he.one h.pair.left ha hb
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
  exact h.before.rung_pack h.pair.left hz hn hv.2.1 (by decide : 0<1)
    (by simpa only [Nat.mul_one] using ht) hp hw hk hu

theorem Peak.rung_pack_free (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p)
    (ht : ∀ r∈z.primeFactors,p^k<r) (hk : 0<k) : RungPack z p k k := by
  have hu := Nat.le_trans (h.interp_half (by omega) hp)
    (Nat.mul_le_mul h.loss.le (term_mono (show (z+1)/2≤z-1 by omega)))
  have hv := h.modulus_square_high hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1,Nat.pow_two] at hv
  have he := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hv hu)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  exact h.rung_pack_side hz hs hf hh hp ht hk (Nat.pow_lt_pow_left he (by omega))

theorem Peak.rung_pack_twice (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p)
    (ht : ∀ r∈z.primeFactors,p^k<r) (hk : 0<k)
    (hm : 9*multiplier (p*q*z)^2≤a (z-1)) : RungPack z p k (2*k) := by
  have hv := (h.rung_product hz hs hf hh hp).2.1
  rw [Nat.pow_succ'] at hv
  have he := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hv (Nat.mul_le_mul_right _ hm))
  have hu := Nat.pow_lt_pow_left he (by omega : k≠0)
  rw [←Nat.pow_mul] at hu
  have hl := h.rung_pack_side (m:=2*k-1) hz hs hf hh hp ht hk (by rwa [Nat.sub_add_cancel (by omega : 1≤2*k)])
  rwa [Nat.sub_add_cancel (by omega : 1≤2*k)] at hl

end A211384Rounding
#print axioms A211384Rounding.Peak.rung_pack_side
#print axioms A211384Rounding.Peak.rung_pack_free
#print axioms A211384Rounding.Peak.rung_pack_twice
