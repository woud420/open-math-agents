import A211384Track22FiniteGreedyOriginWidePayPatternResult

/-!
# The eight primes in a remaining ternary peak
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

structure OriginOct (z p r s t u v w y : Nat) : Prop where
  fp : p ∈ z.primeFactors
  fr : r ∈ z.primeFactors
  fs : s ∈ z.primeFactors
  ft : t ∈ z.primeFactors
  fu : u ∈ z.primeFactors
  fv : v ∈ z.primeFactors
  fw : w ∈ z.primeFactors
  fy : y ∈ z.primeFactors
  hr : p < r
  hs : r < s
  ht : s < t
  hu : t < u
  hv : u < v
  hw : v < w
  hy : w < y
  hset : z.primeFactors = {p,r,s,t,u,v,w,y}


theorem EightFactors.origin_oct (h : EightFactors z) (hz : 0<z)
    (hc : z.primeFactors.card≤8) :
    ∃ p r s t u v w y,OriginOct z p r s t u v w y := by
  obtain ⟨p,r,s,t,u,v,w,y,hp,hr,hs,ht,hu,hv,hw,hy,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  have H {i : Nat} (h : Factor z i) : i∈z.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨prime_iff.mp h.prime,h.dvd,hz.ne'⟩
  refine ⟨p,r,s,t,u,v,w,y,H hp,H hr,H hs,H ht,H hu,H hv,H hw,H hy,h₁,h₂,h₃,h₄,h₅,h₆,h₇,?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply H <;> assumption
  repeat rw [Finset.card_insert_of_notMem (by simp;omega)]
  exact hc

theorem OriginOct.low (o : OriginOct z p r s t u v w y)
    (i : Nat) (hi : i∈z.primeFactors) : p≤ i := by
  have h₁ := o.hr
  have h₂ := o.hs
  have h₃ := o.ht
  have h₄ := o.hu
  have h₅ := o.hv
  have h₆ := o.hw
  have h₇ := o.hy
  rw [o.hset] at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  omega

end A211384Rounding
#print axioms A211384Rounding.EightFactors.origin_oct
#print axioms A211384Rounding.OriginOct.low
