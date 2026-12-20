import A211384Track22FiniteGreedyOriginRaised

/-!
# A singleton cannot pay for an undivided lifted quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem Peak.origin_caps_nonempty (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2)) :
    (originCaps p z).Nonempty := by
  have hp := h.pair.left
  have hz' := Nat.zero_lt_of_lt h.base
  obtain ⟨h₁,h₂,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have hx := h.loss
  by_contra he
  rw [face_old_exact hp h.base h₁ h₂,origin_caps_forget (Nat.zero_lt_of_lt hp.large) hz',
    Finset.not_nonempty_iff_eq_empty.mp he,faceOld,Finset.lcm_empty] at hx
  exact Nat.not_lt_of_ge (q_pos (Nat.zero_lt_of_lt hp.large)
    (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.right.large) hz')) hx

theorem Peak.origin_raised_wide (h : Peak p q z) (hn : ¬Nat.Prime z)
    (hd : w≤d) (hl : l⊆originCaps p z)
    (ht : OriginLeast (originDamped p z b) (originRaised p q) (originWeight z d k) w l) :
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
  have hh : cofaceFree p z i∣Q p i := by
    rw [←hv.1.complement.2.2,coface_free_eq hp hv.1.1]
    exact residual_dvd ..
  have ha := le_trans (Nat.le_of_dvd (q_pos hp hv.1.1)
    (Nat.dvd_trans (origin_damped_dvd (B:=b) hp hv.1.1) hh)) hu
  exact Nat.not_le_of_gt hx (Nat.mul_le_mul (le_trans hd (Nat.le_mul_of_pos_right d
    (Nat.pow_pos (Nat.zero_lt_of_lt hv.2.large)))) ha)

theorem Peak.origin_raised_family (h : Peak p q z) (hz : 27≤z) (hn : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hb : 0<b) (hc : 0<c) (hw : 0<w) (he : w≤d)
    (hv : ∀ i∈originCaps p z,G p (z/i) (q*i)∣c)
    (hd : d^(originCaps p z).card*z^k*b^(z.log2+1)*c≤w*slots p q z) :
    ∃ l⊆originCaps p z,2≤l.card ∧
      OriginLeast (originDamped p z b) (originRaised p q) (originWeight z d k) w l := by
  obtain ⟨l,hl,ht⟩ := origin_bloc_min (h.origin_caps_nonempty hz hs hf)
    (h.origin_raised_all hz hs hf hb hc hw hv hd)
  exact ⟨l,hl,h.origin_raised_wide hn he hl ht,ht⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_raised_family
