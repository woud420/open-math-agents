import A211384Track22FiniteOrbitPrefixFinal
import A211384Track22OrbitReverseLost

/-!
# A single missed multiple during reversal suffices for binary descent
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_reverse_separate (D : Nat → Nat) (hw : j+1≤w)
    (hl : orbitReverse D w n b≤x) (hu : x<orbitReverse D w n (b+1)) :
    orbitReverse D j n b≤roundTo (orbitReverse D j n (b+1)-1) (D (n-j)) := by
  have h₁ : orbitReverse D (j+1) n b<orbitReverse D (j+1) n (b+1) :=
    Nat.lt_of_not_ge fun he=>Nat.not_lt_of_ge (orbit_reverse_lost D hw n b he)
      (Nat.lt_of_le_of_lt hl hu)
  rw [Nat.add_comm j,orbit_reverse_prefix,orbit_reverse_prefix D 1 j n (b+1)] at h₁
  simp only [orbitReverse] at h₁
  by_contra! he
  have h₂ : roundTo (orbitReverse D j n (b+1)-1) (D (n-j))≤
      roundTo (orbitReverse D j n b-1) (D (n-j)) :=
    (round_ge (y:=roundTo (orbitReverse D j n (b+1)-1) (D (n-j)))
      (Nat.dvd_mul_left ..)).mpr (by omega)
  omega

theorem Peak.orbit_half_separate (h : Peak 2 q z)
    (hz : 26≤z) (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) {f : Nat → Nat}
    (hp : ∀ d,1≤d → d<q*z → f d=a d) (hj : j≤q*z)
    (hl : let D := orbitPrefixMod (orbitHalfExtend f (q*z))
          let t := orbitHalfTarget f q z
          roundTo (orbitReverse D j (2*(q*z)) (t+1)-1) (D (2*(q*z)-j)) <
            orbitReverse D j (2*(q*z)) t) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.orbit_half_descent hz hc hs he hp
  left
  rintro ⟨ha,hb⟩
  exact Nat.not_lt_of_ge (orbit_reverse_separate _ (by omega : j+1≤q*z+1) ha hb) hl

end A211384Rounding
#print axioms A211384Rounding.orbit_reverse_separate
#print axioms A211384Rounding.Peak.orbit_half_separate
