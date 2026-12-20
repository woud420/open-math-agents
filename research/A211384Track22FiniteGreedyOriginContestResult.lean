import A211384Track22FiniteGreedyOriginContestFamily

/-!
# A private deficit and common surplus at each of at least two retained deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem OriginCut.two {l : Finset Nat} (h : OriginCut b p z d k l) (hz : 0<z)
    (hd : 0<d) : 2≤l.card := by
  have hh := Finset.card_pos.mpr h.2.1
  by_contra! hn
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show l.card=1 by omega)
  have hi := Finset.mem_singleton_self i
  have ht := (h.2.2 i hi).2
  have hv := ((origin_caps_iff hz).mp (h.1 hi)).1.1
  have := hv.1
  have := hv.2.1
  simp [originOverlap] at ht
  omega

theorem Peak.origin_cut_descent (h : Peak p p z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hd : 0<d) (hw : originCutPrice p z (Nat.lcmUpto b) d k≤a (z-1))
    (hm : ¬OriginAnyCollision p z b)
    (hn : ∀ l : Finset Nat,2≤l.card → ¬OriginCut (Nat.lcmUpto b) p z d k l) :
    FailedComposite p p z ∧ Earlier (p*p*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨l,hl⟩ := h.origin_cut_family hz hc hs hf hh (origin_laminar
    (Nat.zero_lt_of_lt h.pair.left.large) (by omega) hm) (Nat.lcmUpto_pos _) hw
  exact hn l (hl.two (by omega) hd) hl

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_cut_descent
