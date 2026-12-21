import A211384Track22FiniteGreedyOriginSevenFit

/-!
# Excluding all seven-prime bases with least prime below eleven
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_seven_away (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (he : ¬EightFactors z) :
    ∃ q r s t u v w, OriginSept z q r s t u v w ∧ 11≤q ∧ q<p ∧ u≤q*q ∧
      ¬OriginTailRoom q t u v w := by
  obtain ⟨ha,hp,hb⟩ := (h.origin_eleven_repeated hz hs hf hh).resolve_left he
  obtain ⟨q,r,s,t,u,v,w,o,hq,hu,ho⟩ := h.origin_tail_away hz hs hf hh ha
  obtain ⟨i,hi,hc⟩ := hb
  refine ⟨q,r,s,t,u,v,w,o,?_,lt_of_le_of_lt (o.le hi) hc,hu,ho⟩
  by_contra! hlt
  have := joint_orbit_primes (joint_orbit_factor o.fp).prime (by omega)
  obtain rfl : q=7 := by omega
  exact Nat.not_lt_of_ge (o.packed h.before (Nat.le_mul_of_pos_left _
    (Nat.mul_pos (by omega) (by omega))) hu (o.fit_seven hu)) (h.equal_cube hz hs hf hh)

theorem Peak.origin_seven_descent (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hn : ¬Nat.Prime z) (hc : ¬EightFactors z)
    (hp : p≤11 ∨ ∃ r∈z.primeFactors,r<11) :
    FailedComposite p p z ∧ Earlier (p*p*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  obtain ⟨q,r,s,t,u,v,w,o,hq,hu,_⟩ := h.origin_seven_away hz hs hf hh hc
  rcases hp with hp|⟨i,hi,he⟩
  · omega
  have := o.le hi
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_seven_away
#print axioms A211384Rounding.Peak.origin_seven_descent
