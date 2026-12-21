import A211384Track22FiniteOrbitPrefixTarget

/-!
# The two exact reverse bounds at the last known term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitHalfExtend (f : Nat → Nat) (m d : Nat) :=
  if d=m then orbitPrefixMod f m else f d

def OrbitHalfBand (f : Nat → Nat) (q z : Nat) :=
  let m := q*z
  let D := orbitPrefixMod (orbitHalfExtend f m)
  let t := orbitHalfTarget f q z
  orbitReverse D (m+1) (2*m) t ≤ f (m-1) ∧
    f (m-1) < orbitReverse D (m+1) (2*m) (t+1)

theorem orbit_half_band_iff {f : Nat → Nat} (hm : 3≤q*z)
    (hp : ∀ d,1≤d → d<q*z → f d=a d) (ha : a (q*z)=modulus (q*z)) :
    OrbitHalfBand f q z ↔ a (2*(q*z))=orbitHalfTarget f q z := by
  have h₀ : ∀ d,1≤d → d≤q*z → orbitHalfExtend f (q*z) d=a d := by
    intro d hd hl
    unfold orbitHalfExtend
    split
    · rename_i he
      rw [he,orbit_prefix_mod (by omega) (fun j hj hv=>hp _ hj (by omega)),←ha]
    exact hp _ hd (by omega)
  have h₁ : 2*(q*z)-(q*z+1)=q*z-1 := by omega
  have h₂ := orbit_reverse_exact (n:=2*(q*z)) (w:=q*z+1)
    (D:=orbitPrefixMod (orbitHalfExtend f (q*z))) (by omega)
    (by intro j hj hl;exact orbit_prefix_mod (by omega) (fun _ h h'=>h₀ _ h (by omega)))
    (orbitHalfTarget f q z)
  rw [h₁,←hp (q*z-1) (by omega) (by omega)] at h₂
  exact h₂.symm

end A211384Rounding
#print axioms A211384Rounding.orbit_half_band_iff
