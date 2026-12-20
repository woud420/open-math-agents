import A211384Track22FiniteGreedyOriginTransfer

/-!
# The same paid power either recurs on an earlier strict increase or persists on every exchange
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginTriad (p q z b : Nat) :=
  ∃ i j t n, IsPrime t ∧ 0<n ∧ b<t^n ∧
    CornerSupply p z b (t^n) i ∧ CornerSupply q z b (t^n) j ∧
    t^n∣lossDiv p q z ∧
      (OriginRise p q z (t^n) ∨
        (Nat.lcm i j=z ∧ Nat.Coprime (z/i) (z/j) ∧ OriginEdges p q z i j (t^n)))

theorem Peak.origin_triad (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hb : 3≤b) (he : originTriFee b z<lossDiv p q z) :
    OriginTriad p q z b := by
  obtain ⟨i,j,t,n,hi,hj,ht,hw,hd⟩ := h.origin_tri_source (by omega) hs hf he
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz' : 0<z := by omega
  have hc : 1<t^(n+1) := by omega
  have h₀ := (origin_alloc_shared hp hq hz' hi hj hd).1
  have hg := Nat.dvd_trans (Nat.pow_dvd_pow t (by omega : n+1≤n+(n+(n+1)))) hd
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := origin_alloc_shared hp hq hz' hi hj hg
  have h₅ := Nat.dvd_trans h₂ (corner_new_raw (z:=z) hp hq hi.1 hj.1)
  have h₆ := corner_supply h.pair.left h.pair.right hz' hi hj hb hw h₅ h₃
  have h₇ := corner_supply h.pair.right h.pair.left hz' hj hi hb hw
    (by rwa [corner_link_swap]) h₄
  refine ⟨i,j,t,n+1,ht,by omega,hw,h₆,h₇,h₁,?_⟩
  by_cases hv : OriginRise p q z (t^(n+1))
  · exact .inl hv
  have h₈ := (h.high_slot (by omega) hs hf hh).2.1
  have h₉ := h.origin_disjoint hz' h₈ hi hj hc h₅ hv
  exact .inr ⟨h₉,(hi.sep hj h₉).2.2,h.origin_transfer h₈ hi hj h₉ h₆.2.2.1 ht hc hv h₀⟩

theorem Peak.origin_triad_or_unique (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hb : 3≤b) (hw : originTriFee b z*originTriFee b z≤slots p q z) :
    OriginTriad p q z b ∨ (lossDiv p q z≤originTriFee b z ∧ OriginUnique p q z (originTriFee b z)) := by
  rcases lt_or_ge (originTriFee b z) (lossDiv p q z) with he|he
  · exact .inl (h.origin_triad hz hs hf hh hb he)
  exact .inr ⟨he,h.origin_unique he hw⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_triad
#print axioms A211384Rounding.Peak.origin_triad_or_unique
