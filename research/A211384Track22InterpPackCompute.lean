import A211384Track22InterpPackDivisors

/-!
# Verifying all entries of a finite prefix with overflow detection
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem psnext_eq {D : Nat} (hn : 3≤n) (ht : ∀ i, i<n → psget D i=a i) :
    psnext D n=a n := by
  rw [psnext,psmod_eq hn ht,ht _ (by omega),←recurrence hn]

theorem pscompute_spec (hh : 0<pscompute n) :
    pscompute n<18446744073709551616^(n+3) ∧
    ∀ i, i<n+3 → psget (pscompute n) i=a i := by
  induction n with
  | zero =>
    refine ⟨by decide,?_⟩
    intro i hi
    have : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases this with rfl|rfl|rfl <;> decide
  | succ n ih =>
    rw [pscompute] at hh ⊢
    split at hh
    · rename_i hp
      obtain ⟨hl,ht⟩ := ih hp.1
      obtain ⟨hx,hy,hz⟩ := ps_append hp.2 hl
      split <;> try contradiction
      refine ⟨hx,?_⟩
      intro i hi
      by_cases he : i=n+3
      · rw [he,hy];exact psnext_eq (by omega) ht
      exact (hz i (by omega)).trans (ht i (by omega))
    omega

theorem pscompute_get (hh : 0<pscompute n) (hi : i<n+3) :
    psget (pscompute n) i=a i := (pscompute_spec hh).2 i hi

end A211384Rounding
#print axioms A211384Rounding.psnext_eq
#print axioms A211384Rounding.pscompute_spec
#print axioms A211384Rounding.pscompute_get
