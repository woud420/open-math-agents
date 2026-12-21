import A211384Track22FiniteOrbitPrefixQuot

/-!
# The target value at the final binary index from terms strictly below its half
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitHalfTarget (f : Nat → Nat) (q z : Nat) :=
  (f (2*z)/f z/2)*orbitPrefixMod f (q*z)

theorem Peak.orbit_half_target (h : Peak 2 q z) (hz : 26≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) {f : Nat → Nat}
    (hp : ∀ d,1≤d → d<q*z → f d=a d) :
    a (2*(q*z))=orbitHalfTarget f q z := by
  have h₁ := h.pair.right.large
  have h₂ := h.pair.odd
  have h₃ := Nat.mul_le_mul_right z (show 3≤q by omega)
  have h₄ := ((h.strict_or_half hz (by omega) hs hf).1.resolve_left (Nat.not_lt_of_ge he)).2.1
  have h₅ := (h.step_resets (by omega) (by omega) hs hf).2.2
  rw [orbitHalfTarget,orbit_prefix_mod (by omega) (fun d hd hl=>hp _ hd (by omega)),
    hp (2*z) (by omega) (by omega),hp z (by omega) (by omega),←h₅,←quot 2 (q*z)]
  change _=Q 2 z/2*a (q*z)
  rw [h₄,Nat.mul_div_cancel_left _ (by decide : 0<2)]

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_half_target
