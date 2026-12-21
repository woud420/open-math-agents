import A211384Track22FiniteOrbitTrimSparse

/-!
# A necessary pattern for sparse prime support after any cancellation
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OrbitTrimPattern (q z d : Nat) :=
  ∃ S⊆z.primeFactors.erase q,S.card≤d ∧
    (∃ r∈S,∃ s∈S,r<s ∧ s<q) ∧ q<3*(∏ r∈S,(2*(q/r)+1))

theorem Peak.orbit_trim_pattern (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (ht : 0<t) (hd : (A211384Rounding.residual (Q q z) t).primeFactors.card≤d)
    (hl : t*a (z-1)^(d-1)<a (z-1)^(i-2)) :
    OrbitTrimPattern q z d := by
  have hv := positive (by omega : 0<z-1)
  have hx := Nat.zero_lt_of_lt h.pair.right.large
  obtain ⟨S,hS,h₁,h₂⟩ := return_support h.pair.right (by omega : 0<z)
    (h.step_resets (by omega) (by omega) hs hf).2.2 (residual_dvd _ t)
  have h₃ := le_trans h₁ hd
  have h₄ := Finset.Subset.trans hS (Finset.erase_subset _ _)
  have h₅ : Q q z∣t*(∏ r∈S,cofaceFree q z (z/r)) := by
    rw [Nat.mul_comm]
    exact (residual_spec (q_pos hx (by omega : 0<z))).mp h₂
  have h₆ := lt_of_le_of_lt (Nat.mul_le_mul_left t (Nat.pow_le_pow_right hv
    (Nat.sub_le_sub_right h₃ 1))) hl
  have h₇ := h.orbit_trim_sparse hz hs hf hh hi hp hq hw h₄
    (fun hv=> (Finset.mem_erase.mp (hS hv)).1 rfl) ht h₅ h₆
  refine ⟨S,hS,h₃,h₇,?_⟩
  have he : S.card-1< i-2 := Nat.lt_of_not_ge fun hc=>not_lt_of_ge (le_trans
    (Nat.pow_le_pow_right hv hc) (Nat.le_mul_of_pos_left _ ht)) h₆
  by_contra! hu
  have hb := h.orbit_trim_high hz hs hf hh S h₄ (by omega : S.card-1+2≤ i)
    hp hq hw (fun r=>2*(q/r)+1)
    (fun r hr=>⟨(orbit_trim_odd (by omega : 3≤z) (h₄ hr) q).1,
      (orbit_trim_odd (by omega : 3≤z) (h₄ hr) q).2.1⟩)
    (fun r hr=>(orbit_trim_odd (by omega : 3≤z) (h₄ hr) q).2.2) hu h₅ ht
  have hk := le_trans (Nat.le_mul_of_pos_right _ (orbit_trim_gcd_pos hx h₄)) hb
  apply not_lt_of_ge (le_trans _ (Nat.mul_le_mul_right _ hk)) h₆
  rw [←Nat.pow_add,show i-(S.card-1+2)+(S.card-1)=i-2 by omega]

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_trim_pattern
