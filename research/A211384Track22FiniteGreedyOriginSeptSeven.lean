import A211384Track22FiniteGreedyOriginSeptChainAt

/-!
# Excluding seven prime divisors for the repeated prime seven
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_sept_away (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (hp : 5≤p) (hc : z.primeFactors.card≤7) :
    ∃ r∈z.primeFactors,r<p := by
  by_contra! hl
  have hb : 4*((p+1)*(z+1))≤p*p*z := by
    have ht : 25*(p+1)≤6*(p*p) := by
      obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hp
      rw [hu]
      ring_nf
      omega
    have hl := Nat.mul_le_mul_right z ht
    have hv := Nat.mul_le_mul_right (p+1) (by omega : 24*(z+1)≤25*z)
    rw [Nat.mul_assoc 25, Nat.mul_assoc 6] at hl
    rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm (z+1), Nat.mul_comm z] at hv
    omega
  have hw := h.origin_sept_count hz hs hf hh (k:=2) hb (j:=1) (by
    intro r hr he
    rw [Nat.pow_one]
    exact lt_of_le_of_ne (hl r hr) he.symm)
  omega

theorem Peak.origin_sept_seven (h : Peak 7 7 z) (hz : 27≤z)
    (hs : (test 7 7 z).oneSided (a (z-1)+2)) (hf : (test 7 7 z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 7 7 z+1)) : EightFactors z := by
  rcases h.eight_or_cluster (by omega) hs hf hh (.inl rfl) with he|he
  · exact he
  obtain ⟨p,r,s,t,u,v,w,o⟩ := he.origin_sept
  have hl : ∀ r∈z.primeFactors, r<7 → r=5 := by
    intro i hi hh
    have hp : 5≤ i := by
      rw [o.hset] at hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      have := o.hl
      have := o.hr
      have := o.hs
      have := o.ht
      have := o.hu
      have := o.hv
      have := o.hw
      omega
    have := odd_prime_not_even (joint_orbit_factor hi).prime (by omega)
    omega
  obtain ⟨i,hi,he⟩ := h.origin_sept_away hz hs hf hh (by decide) o.card.le
  obtain rfl := hl _ hi he
  have hu := h.origin_sept_partial hz hs hf hh hi
    (by intro r hr he;exact le_of_not_gt (fun hv=>he (hl _ hr hv))) (by decide)
  rw [o.card] at hu
  have ha := h.equal_cube hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at ha
  have hv := h.origin_sept_chain hz ha
  have hb : 36^3≤a z.sqrt^(7-2) := by
    have := (h.high_slot (by omega) hs hf hh).1
    have hr : 36≤z.sqrt := Nat.le_sqrt.mpr (by omega)
    have := above (by omega : 1<z.sqrt)
    exact le_trans (Nat.pow_le_pow_right (by decide : 0<36) (by decide : 3≤7-2))
      (Nat.pow_le_pow_left (by omega) _)
  exact False.elim (Nat.not_lt_of_ge hu (lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (term_mono (by omega : 7*(z/5)≤2*(z-1))))
    (lt_of_lt_of_le hv (by rw [Nat.mul_comm (a (7*z))];exact Nat.mul_le_mul_right _ hb))))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_sept_away
#print axioms A211384Rounding.Peak.origin_sept_seven
