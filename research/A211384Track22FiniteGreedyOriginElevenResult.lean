import A211384Track22FiniteGreedyOriginElevenPair

/-!
# Eight prime divisors for each repeated prime through eleven
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_eleven (h : Peak 11 11 z) (hz : 27≤z)
    (hs : (test 11 11 z).oneSided (a (z-1)+2)) (hf : (test 11 11 z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 11 11 z+1)) : EightFactors z := by
  rcases h.eight_or_cluster (by omega) hs hf hh (.inl rfl) with he|he
  · exact he
  obtain ⟨p,r,s,t,u,v,w,o⟩ := he.origin_sept
  have ht := (h.high_slot (by omega) hs hf hh).1
  have h₁ := h.origin_sept_lifted hz hs hf hh
  have h₂ := origin_eleven_pair o.card (term_mono (by omega : z-1≤(11*z+4)/5))
    (term_mono (by omega : z-1≤2*(z-1)))
  have h₃ := le_trans h₁ (le_trans (Finset.prod_le_prod'
    (fun _ hr=>origin_eleven_factor hr (by omega) (o.min hr))) h₂)
  have ha := h.equal_cube hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at ha
  have hv := h.origin_eleven_chain (by omega) ha
  have hb : 36^3≤a z.sqrt^(z.primeFactors.card-2) := by
    have hr : 36≤z.sqrt := Nat.le_sqrt.mpr (by omega)
    have := above (by omega : 1<z.sqrt)
    rw [o.card]
    exact le_trans (Nat.pow_le_pow_right (by decide : 0<36) (by decide : 3≤7-2))
      (Nat.pow_le_pow_left (by omega) _)
  exact False.elim (Nat.not_lt_of_ge h₃ (lt_of_lt_of_le hv
    (by rw [Nat.mul_comm (a (11*z))];exact Nat.mul_le_mul_right _ hb)))

theorem Peak.origin_eleven_repeated (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) :
    EightFactors z ∨ (SevenCluster z ∧ 13≤p ∧ ∃ r∈z.primeFactors,r<p) := by
  rcases h.origin_sept_repeated hz hs hf hh with he|⟨he,hm,r,hr,hl⟩
  · exact .inl he
  by_cases hv : p=11
  · subst p
    exact .inl (h.origin_eleven hz hs hf hh)
  obtain ⟨p',r',s,t,u,v,w,o⟩ := he.origin_sept
  have := o.min hr
  have := odd_prime_not_even h.pair.left (by omega)
  exact .inr ⟨he,by omega,r,hr,hl⟩

theorem Peak.origin_eleven_descent (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hn : ¬Nat.Prime z) (hc : ¬EightFactors z) (hp : p<13) :
    FailedComposite p p z ∧ Earlier (p*p*z) :=
  h.test_descent (by omega) hn fun hf=> Nat.not_le_of_gt hp
    ((h.origin_eleven_repeated hz hs hf hh).resolve_left hc).2.1

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_eleven
#print axioms A211384Rounding.Peak.origin_eleven_repeated
#print axioms A211384Rounding.Peak.origin_eleven_descent
