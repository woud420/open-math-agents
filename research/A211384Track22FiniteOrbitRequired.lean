import A211384Track22FiniteOrbitSelect

/-!
# A large nearby modulus required for two large side primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_record_side (h : Peak p q z) (hz : 27≤z)
    (hd : Q p z*a (z-1)<6*Q p (z-1))
    (hp : 4*(4*k+16)≤p) (hq : 16*(4*k+16)^2≤q) :
    OrbitRecord (z-1) k := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z≠0)
  rw [show w.succ-1=w by omega] at hd ⊢
  let i := 4*k+16
  have hi : 16≤ i := by unfold i;omega
  have hc := Nat.pow_le_pow_left hi 2
  change 16*i^2≤q at hq
  change 4*i≤p at hp
  apply orbit_record_select (by omega)
  exact h.orbit_interval_jump (by omega) (by omega) (by omega)
    (le_refl (4*k+16)) hd (by omega : 0< i)
    (by omega : 2*(i+i)≤p) (by omega) (by rw [show 4*((i+i)*(i+i))=16*i^2 by ring];exact hq)

theorem Peak.orbit_record_required (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : 16*(4*k+16)^2≤p) (hq : 16*(4*k+16)^2≤q) :
    OrbitRecord (z-1) k := by
  have he := Nat.le_self_pow (by decide : (2:Nat)≠0) (4*k+16)
  rcases h.drop_high hz hs hf hh with hd|hd
  · exact h.orbit_record_side hz hd (by omega) hq
  exact h.symm.orbit_record_side hz hd (by omega) hp

theorem Peak.orbit_record_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : 16*(4*k+16)^2≤p) (hq : 16*(4*k+16)^2≤q)
    (he : ¬OrbitRecord (z-1) k) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc fun hf=>he (h.orbit_record_required hz hs hf hh hp hq)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_record_side
#print axioms A211384Rounding.Peak.orbit_record_required
#print axioms A211384Rounding.Peak.orbit_record_descent
