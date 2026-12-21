import A211384Track22FiniteGreedyOriginOrbitDistinct

/-!
# A four-face test for an earlier counterexample at a repeated prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {D f : Nat→Nat}

def originOrbitAllowance (p z i j : Nat) :=
  ∏ u∈originOrbitFour p (z/i) (z/j) (Nat.gcd i j),multiplier u

theorem Peak.origin_orbit_allowance (h : Peak p p z) (hz : 11≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hi : i∈originCaps p z) (hj : j∈originCaps p z) (hn : j≠i)
    (hm : OriginOrbitMap p z f) :
    originOrbitTicket p z i j f ≤ originOrbitAllowance p z i j := by
  have hp := h.pair.left
  have hz' := Nat.zero_lt_of_lt h.base
  obtain ⟨⟨_,hr⟩,hn'⟩ := (origin_caps_iff hz').mp hi
  obtain ⟨⟨_,ht⟩,hn''⟩ := (origin_caps_iff hz').mp hj
  have hx := h.origin_orbit_base_large hz hs hf hi hj hn
  have hx' := Nat.zero_lt_of_lt hx
  have hpr : p≠z/i := fun he=>hn' (he ▸ Nat.dvd_refl _)
  have hpt : p≠z/j := fun he=>hn'' (he ▸ Nat.dvd_refl _)
  have hrt := origin_caps_distinct hz' hi hj hn.symm
  have hh : Prior (p*p*(z/i*(z/j)*Nat.gcd i j)) := by
    rw [←(origin_orbit_delete hz' hi hj hn).2.2]
    exact h.before
  rw [originOrbitAllowance,←origin_orbit_four hp hr ht hpr hpt hrt hx']
  apply le_trans _ (origin_orbit_total hh hp hr ht hpr hpt hx)
  exact Nat.le_of_dvd (origin_orbit_face_pos hp.large hr.large ht.large hx')
    (Nat.dvd_trans (hm.balance hp hz' hi hj hn _) (residual_dvd ..))

theorem Peak.origin_orbit_descent (h : Peak p p z) (hz : 129≤z) (hn : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hu : 72≤jointBits z) (hi : i∈originCaps p z)
    (he : ∀ j∈originCaps p z,j≠i →
      originOrbitAllowance p z i j ≤ originWeight z (originRate z) (originRateCut z) j) :
    FailedComposite p p z ∧ Earlier (p*p*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  obtain ⟨f,hm⟩ := origin_orbit_map p z ⟨i,hi⟩
  obtain ⟨j,hj⟩ := h.origin_orbit_step hz hn hs hf hh hu (origin_orbit_strip _) hm hi
  exact Nat.not_le_of_gt hj.2.2.1 (le_trans
    (h.origin_orbit_allowance (by omega) hs hf hi hj.1 hj.2.1 hm) (he j hj.1 hj.2.1))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_orbit_allowance
#print axioms A211384Rounding.Peak.origin_orbit_descent
