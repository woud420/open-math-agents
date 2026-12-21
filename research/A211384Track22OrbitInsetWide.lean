import A211384Track22OrbitInsetProduct

/-!
# A doubled product inside both predecessors for indices at least twenty two
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_inset_wide (h : Prior n) (hx : 22 ≤ x) (hy : 22 ≤ y)
    (hn : (x-1)*(y-1) < n) : 2*(a x*a y) < a ((x-1)*(y-1)) := by
  obtain ⟨u,v,hu,hv,ho,ha,hb,ht⟩ :=
    A211384Rounding.orbit_inset_box (by decide : 1 < 5) (by omega : 4*5 ≤ x) (by omega : 4*5 ≤ y)
  let t := u*(v*5)
  change 5*t < 2*(x*y) at ht
  have hs := Nat.mul_le_mul ha hb
  rw [show u*5*(v*5) = 5*t by unfold t;ac_rfl] at hs
  have h₁ := Nat.mul_le_mul hx hy
  have h₂ := Nat.mul_le_mul (show 9*x ≤ 10*(x-1) by omega) (show 9*y ≤ 10*(y-1) by omega)
  rw [Nat.mul_mul_mul_comm 9, Nat.mul_mul_mul_comm 10] at h₂
  have hl : 2*t ≤ (x-1)*(y-1) := by omega
  have hp := h.product hu hv (by decide : 1 < 5) (.inl ho) (by change t < n;omega)
  have hh : a x*a y ≤ a t*7 := by
    rw [show 7 = a 5 by decide]
    exact Nat.le_trans (Nat.mul_le_mul (term_mono ha) (term_mono hb)) hp
  have hm := Nat.mul_le_mul_right (a t) (h.pack_thirtySeven (by omega : 96 ≤ t) (by omega))
  rw [quot] at hm
  have := term_mono hl
  have := positive (by omega : 0 < t)
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_inset_wide
