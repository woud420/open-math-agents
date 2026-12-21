import A211384Track22FiniteOrbitTrimCancel

/-!
# Two small prime deletions in every efficient cover
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {S : Finset Nat}

theorem Peak.orbit_trim_sparse (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (ht : S⊆z.primeFactors) (hnq : q∉S) (hb : 0<t)
    (hd : Q q z∣t*(∏ r∈S,cofaceFree q z (z/r)))
    (hl : t*a (z-1)^(S.card-1)<a (z-1)^(i-2)) :
    ∃ r∈S,∃ s∈S,r<s ∧ s<q := by
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  have h₀ := Nat.le_mul_of_pos_left i (show 0< i by omega)
  have hy := positive (show 0<z-1 by omega)
  have he : S.card-1< i-2 := Nat.lt_of_not_ge fun hv=>not_lt_of_ge (le_trans
    (Nat.pow_le_pow_right hy hv) (Nat.le_mul_of_pos_left _ hb)) hl
  have h₁ : ∃ s∈S,s<q := by
    by_contra! hh'
    have hf' : ∀ r∈S,a (q*(z/r))≤a (1*(z-1)) := by
      intro r hr
      have h₂ := (tie_mass_div (ht hr)).1
      have h₃ := Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (ht hr)).2.1
      rcases (hh' r hr).eq_or_lt with rfl|ha
      · exact False.elim (hnq hr)
      have h₄ := Nat.mul_lt_mul_of_pos_right ha h₂
      exact term_mono (by omega)
    have hm := h.orbit_trim_high hz hs hf hh S ht (by omega : S.card-1+2≤ i)
      hp hq hw (fun _=>1) (fun _ _=>by decide) hf' (by simp;omega) hd hb
    have hk := le_trans (Nat.le_mul_of_pos_right _ (orbit_trim_gcd_pos hq' ht)) hm
    apply not_lt_of_ge (le_trans _ (Nat.mul_le_mul_right _ hk)) hl
    rw [←Nat.pow_add,show i-(S.card-1+2)+(S.card-1)=i-2 by omega]
  obtain ⟨s,hs',hsq⟩ := h₁
  by_contra! hn
  have hu : ∀ r∈S,r≠s → q≤r := by
    intro r hr he'
    by_cases hv : r<s
    · exact False.elim ((hn r hr s hs' hv).not_gt hsq)
    exact hn s hs' r hr (by omega)
  obtain ⟨d,h₁,h₂,h₃⟩ := orbit_trim_cancel hq' (by omega) ht hu hs' hd hb
  have h₄ := h.orbit_trim_one hz hs hf hh hi hp hq hw (ht hs') h₁ h₃
  have h₅ := Nat.gcd_pos_of_pos_right (a (q*(z/s))) (positive (by omega : 0<z))
  exact Nat.not_le_of_gt hl (le_trans (Nat.le_mul_of_pos_right _ h₅) (le_trans h₄ h₂))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_trim_sparse
