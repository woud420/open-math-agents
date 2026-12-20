import A211384Track22FiniteCofaceSlowSlots

/-!
# Descent using either orientation and all smaller slot counts
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.slow_all (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hi : 0< i) (hp : 60≤p) (hq : 60≤q)
    (he : 16*i^2≤p) (hu : 16*i^2≤q)
    (hk : 2≤k) (hl : k≤slots p q z) :
    (k*a (z-1))^(i+1)*slots p q z^i*a (z-1)<
      (a (z-1)+1+3*k)^(i+1)*multiplier (p*q*z)^i*a (3*(z-1)) := by
  have hh := h.drop_at hz hs hf (by omega) hl
  have h₁ := Nat.le_self_pow (by decide : (2:Nat)≠0) i
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z≠0)
  rw [show w.succ-1=w by omega]
  rcases hh with hd|hd
  · exact h.slow_falls hp hq (by omega) hi (by omega) hu hd (by omega)
  have hh := h.symm.slow_falls hq hp (by omega) hi (by omega) he hd (by omega)
  rwa [slots_swap,Nat.mul_comm q p] at hh

theorem Peak.slow_all_descent (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hi : 0< i) (hp : 60≤p) (hq : 60≤q)
    (he : 16*i^2≤p) (hu : 16*i^2≤q)
    (hk : 2≤k) (hl : k≤slots p q z)
    (hv : (a (z-1)+1+3*k)^(i+1)*multiplier (p*q*z)^i*a (3*(z-1))≤
      (k*a (z-1))^(i+1)*slots p q z^i*a (z-1)) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  exact h.test_descent (by omega) hc fun hf =>
    Nat.not_le_of_lt (h.slow_all hz hs hf hi hp hq he hu hk hl) hv

end A211384Rounding
#print axioms A211384Rounding.Peak.slow_all
#print axioms A211384Rounding.Peak.slow_all_descent
