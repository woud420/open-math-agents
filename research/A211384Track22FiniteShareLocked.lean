import A211384Track22FiniteSharePower

/-!
# Two primes force unique sources and large powers at both multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ShareFixed (x r d w : Nat) :=
  SideSource 2 x r d w ∧ ∀ i u, SideSource 2 x r i u → i=d ∧ u=w

def ShareLocked (x V c : Nat) :=
  ∃ t r s, x=15*t ∧ IsPrime r ∧ IsPrime s ∧ r≠s ∧ r∣V ∧ s∣V ∧
    ShareFixed x r (5*t) 3 ∧ ShareFixed x s (3*t) 5 ∧
    SharePower V r (10*t) c t ∧ SharePower V s (6*t) c t

theorem ShareOrigins.lock (h : ShareOrigins x b r s i j u v)
    (hg : TieGap n (2*x) c) (hh : Prior n) (hx : 6≤x) (hn : x≤n)
    (hc : ¬IsPrime x) (hu : a (x-1)<c*residual (Q 2 x) b) (ho : j≤ i) :
    ShareLocked x (residual (Q 2 x) b) c := by
  obtain ⟨rfl,rfl⟩ := h.rigid hg hh hx hn hc hu ho
  have h₁ := h.source.base
  have h₂ := h.other.base
  obtain ⟨t,ht⟩ : 15∣x := by omega
  have hp : ShareFixed x r i 3 := by
    refine ⟨h.source,?_⟩
    intro d w hs
    have hv : ShareOrigins x b r s d j w 5 :=
      { h with source := hs }
    have hex := hv.exact hg hh hx hn hc hu
    have := hs.base
    rcases hex with ⟨rfl,_⟩|⟨_,hf⟩ <;> omega
  have hq : ShareFixed x s j 5 := by
    refine ⟨h.other,?_⟩
    intro d w hs
    have hv : ShareOrigins x b r s i d 3 w :=
      { h with other := hs }
    have hex := hv.exact hg hh hx hn hc hu
    have := hs.base
    rcases hex with ⟨_,rfl⟩|⟨hf,_⟩ <;> omega
  have hi : i=5*t := by omega
  have hj : j=3*t := by omega
  clear h₁ h₂
  subst x i j
  refine ⟨t,r,s,rfl,h.first,h.second,h.different,h.left,h.right,hp,hq,?_,?_⟩
  · rw [show 10*t=2*(5*t) by omega]
    exact h.power hh (by omega) hn hu (Or.inr ⟨rfl,rfl⟩)
  rw [show 6*t=2*(3*t) by omega]
  exact h.swap.power hh (by omega) hn hu (Or.inl ⟨rfl,rfl⟩)

theorem share_locked (h : Prior n) (hx : 6≤x) (hn : x≤n)
    (hc : ¬IsPrime x) (hm : a (2*x)=modulus (2*x))
    (hg : TieGap n (2*x) c) (hu : a (x-1)<c*residual (Q 2 x) b)
    (he : ¬ThreeDistinct (residual (Q 2 x) b)) (hv : ShareSplit (residual (Q 2 x) b)) :
    ShareLocked x (residual (Q 2 x) b) c := by
  obtain ⟨r,s,hr,hs,hd,hl,ht⟩ := hv
  obtain ⟨i,u,hi⟩ := side_source twoPrime (by omega) hm hr (Nat.dvd_trans hl (residual_dvd ..))
  obtain ⟨j,v,hj⟩ := side_source twoPrime (by omega) hm hs (Nat.dvd_trans ht (residual_dvd ..))
  have ho : ShareOrigins x b r s i j u v := ⟨hr,hs,hd,hl,ht,he,hi,hj⟩
  rcases Nat.le_total j i with hh|hh
  · exact ho.lock hg h hx hn hc hu hh
  exact ho.swap.lock hg h hx hn hc hu hh

end A211384Rounding
#print axioms A211384Rounding.ShareOrigins.lock
#print axioms A211384Rounding.share_locked
