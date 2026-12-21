import A211384Track22FiniteOrbitPrefixCost

/-!
# Testing any proposed upper bound on the unshared part of the factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OrbitPrefixAllows (f : Nat → Nat) (p z i t : Nat) :=
  let u := f (z-1)
  let v := 7*(t*(orbitPrefixOther f p z i*f z))
  f (p*z/2)<orbitReverseAt (orbitPrefixMod f) (p*z) (p*z/2) ((v+u-1)/u)

theorem orbit_prefix_allows {f : Nat → Nat} (hp : IsPrime p) (hz : 1<z)
    (hf : ∀ d,1≤d → d≤p*z/2 → f d=a d) (hi : i∈primeRows z) (t : Nat) :
    OrbitPrefixAllows f p z i t ↔
      a (z-1)*a (p*z-1)<7*(t*(orbitOther p z i*a z)) := by
  have h₀ := Nat.mul_le_mul_right z (show 2≤p from hp.large)
  have h₁ := orbit_prefix_cost hp hz hf hi
  unfold OrbitPrefixAllows
  dsimp only
  rw [h₁.2.1,h₁.1,hf (z-1) (by omega) (by omega),hf (p*z/2) (by omega) (by omega),
    ←orbit_reverse_ratio (by omega) (by omega)
      (by intro j hj hl;exact orbit_prefix_mod (by omega) (fun _ h h'=>hf _ h (by omega)))
      (positive (by omega : 0<z-1))]

theorem orbit_prefix_tall {f : Nat → Nat} (hp : IsPrime p) (hz : 1<z)
    (hf : ∀ d,1≤d → d≤p*z/2 → f d=a d) (hi : i∈primeRows z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) (ht : TallJump p z)
    (hl : ¬OrbitPrefixAllows f p z i t) : t<orbitPrefixUnique f p z i := by
  rw [(orbit_prefix_cost hp hz hf hi).2.2]
  by_contra! hh
  apply hl
  rw [orbit_prefix_allows hp hz hf hi]
  unfold TallJump at ht
  rw [orbit_unique_mod hp hz hi he ha] at ht
  exact ht.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hh))

end A211384Rounding
#print axioms A211384Rounding.orbit_prefix_allows
#print axioms A211384Rounding.orbit_prefix_tall
