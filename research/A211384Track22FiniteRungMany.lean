import A211384Track22FiniteRungCount

/-!
# A growing count without any multiplier restriction
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.rung_scale_side (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (ht : ∀ r∈z.primeFactors,p^k<r) (hp : 3≤p) :
    Q p z^k*a z≤a (z-1)^z.primeFactors.card := by
  have hv := h.high_slot (by omega) hs hf hh
  obtain ⟨ha,hb,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have hq := h.pair.right.large
  have hu : ∀ b, RungCover z 1 b → a (1*z)∣b := by
    intro b he
    rw [Nat.one_mul,ha]
    by_contra! hm
    obtain ⟨s,i,hs,hi,hv⟩ := missing_modulus hm
    exact hv (by simpa only [Nat.one_mul] using he s i hs hi)
  have hw : ∀ b, RungCover z (p*1) b → Q p z*a (1*z)∣b := by
    intro b he
    rw [Nat.mul_one] at he
    rw [Nat.one_mul,quot]
    exact he.one h.pair.left ha hb
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
  have hr := h.before.rung_scale_count h.pair.left (by omega) hn hv.2.1
    (by decide : 0<1) (k:=k) (by simpa only [Nat.mul_one] using ht) hp hu hw
  rwa [Nat.one_mul] at hr

theorem Peak.rung_scale_weight (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p)
    (ht : ∀ r∈z.primeFactors,p^k<r) :
    a z^(k+1)≤a (z-1)^(z.primeFactors.card+k) := by
  have hu := h.rung_scale_side hz hs hf hh ht hp
  have hv := Nat.le_trans (h.interp_half (by omega) hp)
    (Nat.mul_le_mul h.loss.le (term_mono (show (z+1)/2≤z-1 by omega)))
  rw [Nat.pow_succ, Nat.pow_add]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hv k))
  rw [Nat.mul_pow,Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ hu

theorem Peak.rung_scale_many (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p)
    (ht : ∀ r∈z.primeFactors,p^k<r) :
    k+2<z.primeFactors.card := by
  have hu := h.rung_scale_weight hz hs hf hh hp ht
  have hv := h.modulus_square_high hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at hv
  have hh := Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left hv (by omega : k+1≠0)) hu
  rw [←Nat.pow_mul] at hh
  have hy := step_base_size (by omega : 26≤z)
  have := (Nat.pow_lt_pow_iff_right (by omega : 1<a (z-1))).mp hh
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.rung_scale_side
#print axioms A211384Rounding.Peak.rung_scale_weight
#print axioms A211384Rounding.Peak.rung_scale_many
