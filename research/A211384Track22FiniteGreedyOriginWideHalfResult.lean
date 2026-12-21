import A211384Track22FiniteGreedyOriginWideHalf

/-!
# A forced small prime and a forced numerical descent
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_wide_half_descent (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hn : ¬Nat.Prime z) (he : ¬EightFactors z)
    (ht : ∀ i∈z.primeFactors,p≤2*i)
    (hl : 2*2^(originBelow p z).card+5≤p ∨ 261≤p ∨ (originBelow p z).card≤3) :
    FailedComposite p p z ∧ Earlier (p*p*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  obtain ⟨ha,hb,hc⟩ := h.origin_wide_half hz hs hf hh he ht
  omega

theorem Peak.origin_wide_forced (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (he : ¬EightFactors z)
    (hl : 261≤p ∨ (originBelow p z).card≤3) :
    ∃ q r s t u v w,OriginSept z q r s t u v w ∧ 11≤q ∧ 2*q<p ∧ r<p ∧
      u≤q*q ∧ ¬OriginTailRoom q t u v w := by
  obtain ⟨q,r,s,t,u,v,w,o,hq,hr,_,hu,hw⟩ := h.origin_wide_second hz hs hf hh he
  refine ⟨q,r,s,t,u,v,w,o,hq,?_,hr,hu,hw⟩
  by_contra! hq'
  have ht : ∀ i∈z.primeFactors,p≤2*i := by
    intro i hi
    have := o.le hi
    omega
  obtain ⟨_,ha,hb⟩ := h.origin_wide_half hz hs hf hh he ht
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_wide_half_descent
#print axioms A211384Rounding.Peak.origin_wide_forced
