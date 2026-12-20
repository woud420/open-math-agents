import A211384Track22FiniteShareLarge

/-!
# The surviving primes enter exactly at two thirds and two fifths of the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem ShareOrigins.rigid (h : ShareOrigins x b r s i j u v)
    (hg : TieGap n (2*x) c) (hh : Prior n) (hx : 6≤x) (hn : x≤n)
    (hc : ¬IsPrime x) (hu : a (x-1)<c*residual (Q 2 x) b) (ho : j≤ i) :
    u=3 ∧ v=5 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.large hg hh hx hn hc hu ho
  have hl := h.source.larger
  have hi := h.source.positive
  have hj := h.other.positive
  have hv := h.source.base
  have hw := h.other.base
  have hp := h.source.missing
  have hq := h.other.missing
  have hu₁ : u=3 ∨ u=5 := by omega
  rcases hu₁ with hu₁|hu₁
  · omega
  have hv₁ : v=7 ∨ v=9 := by omega
  subst u
  rcases hv₁ with hv₁|hv₁
  · subst v
    have h₇ := h.different_deletions hg hh hx hn hc hu
      (show Removed 2 x i from ⟨5,fivePrime,by decide,hv⟩)
      (show Removed 2 x j from ⟨7,prime_iff.mpr (by decide),by decide,hw⟩)
      (Nat.dvd_refl _) (Nat.dvd_refl _)
    unfold ShareMate at h₇
    omega
  subst v
  obtain ⟨t,ht⟩ : 45∣x := by omega
  have he := h.cost (by omega) hu
  rw [ht,show i=9*t by omega,show j=5*t by omega] at he
  exact False.elim (Nat.not_lt_of_ge (hh.origin_ninth (by omega) (by omega)
    (by rwa [show j=5*t by omega] at h₄)) he)

theorem ShareOrigins.exact (h : ShareOrigins x b r s i j u v)
    (hg : TieGap n (2*x) c) (hh : Prior n) (hx : 6≤x) (hn : x≤n)
    (hc : ¬IsPrime x) (hu : a (x-1)<c*residual (Q 2 x) b) :
    (u=3 ∧ v=5) ∨ (u=5 ∧ v=3) := by
  rcases Nat.le_total j i with hv|hv
  · exact Or.inl (h.rigid hg hh hx hn hc hu hv)
  exact Or.inr (h.swap.rigid hg hh hx hn hc hu hv).symm

end A211384Rounding
#print axioms A211384Rounding.ShareOrigins.rigid
#print axioms A211384Rounding.ShareOrigins.exact
