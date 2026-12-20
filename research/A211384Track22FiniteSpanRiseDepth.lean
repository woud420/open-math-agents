import A211384Track22FiniteSpanRiseSplit

/-!
# A dense interval of prime factors below a prescribed cutoff
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b : Nat}

theorem Peak.span_rise_depth (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 4*2^k≤q+1)
    (hk : 0<k) (hu : 0<u) (hv : v+w=2*k)
    (hl : ∀ r∈z.primeFactors,q≤r) (ht : z<q^(u*((w+1)*u+1))) :
    ∃ e, ScalePacket z q q e ∧ v+1<e.card ∧ ∀ r∈e,r≤q^u := by
  have hp := h.pair.right.large
  have hn := h.span_rise_width hz hs hf hh hd hq hl
  have hm : RungPack z q 1 (2*k+1) := by
    unfold RungPack
    rw [Nat.pow_one]
    exact hn
  have hz' : 196≤z := by
    have h₁ := A211384Rounding.span_grid_density (by omega) hp hm
    have h₂ := Nat.pow_le_pow_right (by decide : 0<2) hk
    exact Nat.le_trans (by decide : 196≤7^4)
      (Nat.le_trans (Nat.pow_le_pow_left (by omega : 7≤q) _)
      (Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) h₁.1))
  have hr : ∀ r∈rungFront q z u,q<r := by
    intro r hr
    obtain ⟨hr,_,hn⟩ := Finset.mem_filter.mp hr
    have := hl r hr
    omega
  have hw : ¬ScaleWidth q (rungFront q z u) (v+1) := by
    intro hw
    have h₁ := h.span_rise_split hz hs hf hh hd hq hk hu hv hr hw hz'
    exact Nat.not_le_of_gt ht (A211384Rounding.span_grid_density (by omega) hp h₁).1
  unfold ScaleWidth at hw
  push Not at hw
  obtain ⟨i,hi,hw⟩ := hw
  refine ⟨_,⟨?_,?_⟩,hw,?_⟩
  · intro r hh'
    have hm := (Finset.mem_filter.mp hh').1
    obtain ⟨ha,hb,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hm).1
    exact ⟨⟨prime_iff.mpr ha,hb⟩,hr r hm⟩
  · intro r hh' s hs'
    exact Nat.lt_of_lt_of_le (Finset.mem_filter.mp hh').2.2
      (Nat.mul_le_mul_left _ (Finset.mem_filter.mp hs').2.1)
  intro r hh'
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp hh').1).2.1

end A211384Rounding
#print axioms A211384Rounding.Peak.span_rise_depth
