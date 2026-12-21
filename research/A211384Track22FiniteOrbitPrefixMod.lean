import A211384Track22FiniteOrbitShadeCutoffDescent
import A211384Track22OrbitReverseLimit

/-!
# A test for strict doubling using just the lower half
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitPrefixMod (f : Nat → Nat) (j : Nat) :=
  ((Finset.Icc 1 (j/2)).filter (fun d=>d∣j)).lcm f

theorem orbit_prefix_mod {f : Nat → Nat} (hj : 2≤j)
    (hf : ∀ d, 1≤d → d≤j/2 → f d=a d) :
    orbitPrefixMod f j=modulus j := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro d hd
    obtain ⟨hu,hv⟩ := Finset.mem_filter.mp hd
    obtain ⟨hx,hy⟩ := Finset.mem_Icc.mp hu
    rw [hf _ hx hy]
    exact (part_spec _ _ _).mp (dvd_refl _) d hx (by omega) hv
  apply (part_spec _ _ _).mpr
  intro d h₁ h₂ h₃
  have hl : d≤j/2 := by
    obtain ⟨t,ht⟩ := h₃
    have ht' : 2≤t := by
      by_contra! h
      rcases (by omega : t=0 ∨ t=1) with rfl|rfl <;> simp at ht <;> omega
    have h₄ := Nat.mul_le_mul_left d ht'
    omega
  rw [←hf d h₁ hl]
  exact Finset.dvd_lcm (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h₁,hl⟩,h₃⟩)

def OrbitPrefixJump (f : Nat → Nat) (n : Nat) :=
  f (n/2)<orbitReverseLimit (orbitPrefixMod f) n (n-1-n/2)

theorem orbit_prefix_jump {f : Nat → Nat} (hn : 4≤n)
    (hf : ∀ d, 1≤d → d≤n/2 → f d=a d) :
    OrbitPrefixJump f n ↔ 2*a (n-1)<a n := by
  unfold OrbitPrefixJump
  rw [hf (n/2) (by omega) (by omega),orbit_limit_iff
    (D:=orbitPrefixMod f) (w:=n-1-n/2) (by omega) (by
      intro j h₁ h₂
      exact orbit_prefix_mod (by omega) (fun d hd hl=>hf _ hd (by omega))),
    show n-1-(n-1-n/2)=n/2 by omega]

end A211384Rounding
#print axioms A211384Rounding.orbit_prefix_mod
#print axioms A211384Rounding.orbit_prefix_jump
