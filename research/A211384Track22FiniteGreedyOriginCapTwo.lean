import A211384Track22FiniteGreedyOriginBranchResult

/-!
# A repeated prime requires two independent prime deletions away from that prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_caps_two (h : Peak p p z) (hz : 27≤z) (hn : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2)) :
    2≤(originCaps p z).card := by
  have hz' := Nat.zero_lt_of_lt h.base
  have hp := h.pair.left
  have hp' := Nat.zero_lt_of_lt hp.large
  have ht := Finset.card_pos.mpr (h.origin_caps_nonempty hz hs hf)
  by_contra! hl
  obtain ⟨i,he⟩ := Finset.card_eq_one.mp (show (originCaps p z).card=1 by omega)
  have hh := ((origin_caps_iff hz').mp (show i∈originCaps p z by rw [he];simp)).1
  have hx := rise_cut_large h.base (fun h=>hn (prime_iff.mp h)) hh
  obtain ⟨ha,hb,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have hd : Q p z∣residual (Q p i) (Q (z/i) i) := by
    rw [face_old_exact hp h.base ha hb,origin_caps_forget hp' hz',he,faceOld,Finset.lcm_singleton]
    have hu : cofaceFree p z i = residual (Q p i) (Q (z/i) i) := by
      conv => lhs;arg 2;rw [←hh.1.complement.2.2]
      exact coface_free_eq hp' hh.1.1
    simp [hu]
  have hu : Peak p p (z/i*i) := by rw [hh.1.complement.2.2];exact h
  exact hu.exclude_pair hh.2 hx (by rw [hh.1.complement.2.2];exact hd)
    (by rw [hh.1.complement.2.2];exact hd)

theorem origin_caps_small_prime (hp : IsPrime p) (hz : 0<z) (he : z=p*x)
    (hl : 2≤(originCaps p z).card) : ∃ i∈originCaps p z,(z/i)^2≤x := by
  obtain ⟨i,hi,j,hj,hn⟩ := Finset.one_lt_card.mp hl
  have hv : ∀ u∈originCaps p z,z/u∣x := by
    intro u hu
    have hh := (origin_caps_iff hz).mp hu
    apply (hp.coprime_of_not_dvd hh.2).symm.dvd_of_dvd_mul_left
    rw [←he];exact hh.1.1.complement.2.1
  have hc := (Nat.coprime_primes
    (prime_iff.mp ((origin_caps_iff hz).mp hi).1.2)
    (prime_iff.mp ((origin_caps_iff hz).mp hj).1.2)).mpr
    (origin_caps_distinct hz hi hj hn)
  have hx := Nat.le_of_dvd (Nat.pos_of_mul_pos_left (he ▸ hz))
    (hc.mul_dvd_of_dvd_of_dvd (hv i hi) (hv j hj))
  rcases Nat.le_total (z/i) (z/j) with hh|hh
  · exact ⟨i,hi,by rw [pow_two];exact le_trans (Nat.mul_le_mul_left _ hh) hx⟩
  exact ⟨j,hj,by rw [pow_two];exact le_trans (Nat.mul_le_mul_right _ hh) hx⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_caps_two
#print axioms A211384Rounding.origin_caps_small_prime
