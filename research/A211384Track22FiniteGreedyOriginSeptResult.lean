import A211384Track22FiniteGreedyOriginSeptLift

/-!
# The equal-side peak at three requires eight distinct prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem OriginSept.card (o : OriginSept z p r s t u v w) : z.primeFactors.card=7 := by
  have h₁ := o.hr
  have h₂ := o.hs
  have h₃ := o.ht
  have h₄ := o.hu
  have h₅ := o.hv
  have h₆ := o.hw
  rw [o.hset]
  repeat rw [Finset.card_insert_of_notMem (by simp;omega)]
  rfl

theorem Peak.origin_sept_three (h : Peak 3 3 z) (hz : 27≤z)
    (hs : (test 3 3 z).oneSided (a (z-1)+2)) (hf : (test 3 3 z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 3 3 z+1)) : EightFactors z := by
  rcases h.eight_or_cluster (by omega) hs hf hh (.inl rfl) with he|he
  · exact he
  obtain ⟨p,r,s,t,u,v,w,o⟩ := he.origin_sept
  have hp := joint_orbit_primes (joint_orbit_factor o.fp).prime o.hl
  exfalso
  by_cases hl : 9<p
  · have hv : ∀ d∈z.primeFactors,3^2<d := by
      intro d hd
      rw [o.hset] at hd
      simp only [Finset.mem_insert,Finset.mem_singleton] at hd
      have h₁ := o.hr
      have h₂ := o.hs
      have h₃ := o.ht
      have h₄ := o.hu
      have h₅ := o.hv
      have h₆ := o.hw
      have : 3^2=9 := by decide
      omega
    have := h.root_equal hz hs hf hh hv
    have := o.card
    omega
  obtain ⟨x,hx⟩ := (joint_orbit_factor o.fp).dvd
  have hx' := Nat.pos_of_mul_pos_left (show 0<p*x by omega)
  subst z
  obtain ⟨hm,ha,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have hb := h.before.origin_sept_lift hx' (Nat.le_mul_of_pos_left _ (by decide))
    o (by omega) hm ha
  exact Nat.not_lt_of_ge hb (h.rung_fifth hz hs hf hh (by decide))

theorem Peak.origin_sept_descent (h : Peak 3 3 z) (hz : 27≤z)
    (hs : (test 3 3 z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 3 3 z+1)) (hc : ¬EightFactors z) (hn : ¬Nat.Prime z) :
    FailedComposite 3 3 z ∧ Earlier (3*3*z) :=
  h.test_descent (by omega) hn fun hf=>hc (h.origin_sept_three hz hs hf hh)

end A211384Rounding
#print axioms A211384Rounding.OriginSept.card
#print axioms A211384Rounding.Peak.origin_sept_three
#print axioms A211384Rounding.Peak.origin_sept_descent
