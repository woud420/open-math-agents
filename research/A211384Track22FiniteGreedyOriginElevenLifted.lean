import A211384Track22FiniteGreedyOriginElevenChain

/-!
# Saving the original lower factors in the presence of a repeated prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_sept_lifted (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    :
    a (p*z)*a (Nat.sqrt z)^(z.primeFactors.card-2)≤
      ∏ r∈z.primeFactors, if r=p then a (z/r) else a (p*(z/r)) := by
  have hp := h.pair.left.large
  have hz' : 0<z := by omega
  obtain ⟨hm,ha,_⟩ := h.step_resets (by omega) (by omega) hs hf
  let f := fun r=>if r=p then a (z/r) else a (p*(z/r))
  have h₁ : a (p*z)*a (Nat.sqrt z)^(z.primeFactors.card-2)≤∏ r∈z.primeFactors, f r := by
    let g := fun r=>if r=p then 1 else Q p (z/r)
    have h₂ : Q p z≤∏ r∈z.primeFactors,g r := by
      rw [Q,ha]
      change K p z≤_
      have h₃ : 0<∏ r∈z.primeFactors,g r := by
        apply Finset.prod_pos
        intro r hr
        unfold g
        split
        · exact Nat.one_pos
        exact q_pos (by omega) (tie_mass_div hr).1
      apply Nat.le_of_dvd h₃
      by_contra hn
      obtain ⟨r,x,hr,hv',hd,hl'⟩ := factor_missing h.pair.left hz' hn
      have hr' := Nat.mem_primeFactors.mpr ⟨prime_iff.mp hr,show r∣z from ⟨x,hd⟩,by omega⟩
      apply hl'
      apply Nat.dvd_trans (residual_dvd ..)
      have h₄ := Finset.dvd_prod_of_mem g hr'
      rw [show g r=Q p x by unfold g;rw [if_neg hv',hd,Nat.mul_div_cancel_left _ (Nat.zero_lt_of_lt hr.large)]] at h₄
      exact h₄
    have h₅ : ∀ b, RungCover z 1 b → a z∣b := by
      intro b hb
      rw [hm]
      by_contra hn
      obtain ⟨r,x,hr,hd,hl'⟩ := missing_modulus hn
      exact hl' (by simpa only [Nat.one_mul] using hb r x hr hd)
    have h₆ := root_product h.base (h.high_slot (by omega) hs hf hh).2.1 (by decide : 0<1) h₅
    have h₇ := Nat.mul_le_mul h₂ h₆
    rw [←Nat.mul_assoc,quot,←Finset.prod_mul_distrib] at h₇
    apply le_trans h₇
    exact le_of_eq (Finset.prod_congr rfl (by
      intro r _
      by_cases he : r=p
      · simp only [f,g,if_pos he,Nat.one_mul]
      simp only [f,g,if_neg he,Nat.one_mul,quot]))
  exact h₁

theorem origin_eleven_factor (hr : r∈z.primeFactors) (hz : 50≤z) (hl : 5≤r) :
    (if r=11 then a (z/r) else a (11*(z/r)))≤
      (if r=5 then originElevenL z else if r=7 then originElevenR z else a (z-1)) := by
  have hh := joint_orbit_primes (joint_orbit_factor hr).prime hl
  split
  next he =>
    rw [if_neg (by omega : r≠5),if_neg (by omega : r≠7)]
    exact term_mono (by have := (tie_mass_div hr).2;omega)
  next he =>
    split
    next he₅ =>
      subst r
      exact term_mono (by omega : 11*(z/5)≤(11*z+4)/5)
    split
    next he₇ =>
      subst r
      exact term_mono (by omega : 11*(z/7)≤2*(z-1))
    next he₇ =>
      have hh' := Nat.mul_lt_mul_of_pos_right (show 11<r by omega) (tie_mass_div hr).1
      rw [Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hr).2.1] at hh'
      exact term_mono (by omega)

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_sept_lifted
#print axioms A211384Rounding.origin_eleven_factor
