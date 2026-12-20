import A211384Track22FiniteGreedyOriginSurge

/-!
# Recovering the multiple-row obstruction after accounting for excess factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem Peak.origin_coal_all (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hb : 0<b) (hc : 0<c) (hw : 0<w)
    (hv : ∀ i∈originCaps p z,originSurge p q z i∣c)
    (hd : d^(originCaps p z).card*z^k*b^(z.log2+1)*c≤w*slots p q z) :
    OriginBloc (originDamped p z b) (originCoal p q z) (originWeight z d k) w (originCaps p z) := by
  have hz' := Nat.zero_lt_of_lt h.base
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hh : originCaps p z⊆primeRows z := Finset.filter_subset ..
  have ht := Nat.mul_lt_mul_of_pos_left
    (coface_price h.pair.right.large h.pair.left.large hz').1 hw
  obtain ⟨h₁,h₂,h₃⟩ := h.step_resets (by omega) (by omega) hs hf
  rw [slots_swap,←Nat.mul_assoc,face_old_exact h.pair.left h.base h₁ h₂,
    face_new_exact h.pair.left h.pair.right h.base h₁ h₂ h₃,origin_caps_forget hp hz'] at ht
  obtain ⟨hu,hx⟩ := origin_damped_all hp hz' hh b
  have hy := Nat.le_of_dvd (Nat.mul_pos hu (Nat.pow_pos hb)) hx
  have hg := Nat.le_of_dvd (Nat.mul_pos (face_new_pos h.pair.left.large hq hz'
    (Finset.Subset.refl _)) hc) (show
      (originCaps p z).lcm (originCoal p q z) ∣ faceNext p q z (primeRows z)*c from
      Finset.lcm_dvd (fun i hi=>Nat.mul_dvd_mul (Finset.dvd_lcm (hh hi)) (hv i hi)))
  have ha : ∏ i∈originCaps p z,originWeight z d k i ≤ d^(originCaps p z).card*z^k := by
    unfold originWeight
    rw [Finset.prod_mul_distrib,Finset.prod_const]
    exact Nat.mul_le_mul_left _ (origin_cap_weight hz' p k (Finset.Subset.refl _))
  unfold OriginBloc
  apply Nat.lt_of_mul_lt_mul_right (a:=b^(z.log2+1))
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hg))
  have h₄ := lt_of_le_of_lt (Nat.mul_le_mul_right _ hd) (lt_of_lt_of_le ht
    (Nat.mul_le_mul_left _ hy))
  convert h₄ using 1 <;> ac_rfl

theorem Peak.origin_coal_wide (h : Peak p q z) (hn : ¬Nat.Prime z)
    (hd : w≤d) (hl : l⊆originCaps p z)
    (ht : OriginLeast (originDamped p z b) (originCoal p q z) (originWeight z d k) w l) :
    2≤l.card := by
  have hz := Nat.zero_lt_of_lt h.base
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  by_contra! he
  have := Finset.card_pos.mpr ht.1
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show l.card=1 by omega)
  have hv := ((origin_caps_iff hz).mp (hl (Finset.mem_singleton_self i))).1
  have hi := rise_cut_large h.base (fun h=>hn (prime_iff.mp h)) hv
  have hu := h.before p q i h.pair hi (Nat.mul_lt_mul_of_pos_left hv.1.2.1 (Nat.mul_pos hp hq))
  have hx := ht.2.1
  simp [OriginBloc,originWeight] at hx
  have ha := le_trans (Nat.le_of_dvd (coface_free_pos hp hv.1.1)
    (origin_damped_dvd (B:=b) hp hv.1.1)) (origin_coal_lower hp hq hv.1 hu)
  exact Nat.not_le_of_gt hx (Nat.mul_le_mul (le_trans hd (Nat.le_mul_of_pos_right d
    (Nat.pow_pos (Nat.zero_lt_of_lt hv.2.large)))) ha)

theorem Peak.origin_coal_family (h : Peak p q z) (hz : 27≤z) (hn : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hb : 0<b) (hc : 0<c) (hw : 0<w) (he : w≤d)
    (hv : ∀ i∈originCaps p z,originSurge p q z i∣c)
    (hd : d^(originCaps p z).card*z^k*b^(z.log2+1)*c≤w*slots p q z) :
    ∃ l⊆originCaps p z,2≤l.card ∧
      OriginLeast (originDamped p z b) (originCoal p q z) (originWeight z d k) w l := by
  obtain ⟨l,hl,ht⟩ := origin_bloc_min (h.origin_caps_nonempty hz hs hf)
    (h.origin_coal_all hz hs hf hb hc hw hv hd)
  exact ⟨l,hl,h.origin_coal_wide hn he hl ht,ht⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_coal_family
