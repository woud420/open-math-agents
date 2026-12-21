import A211384Track22FiniteGreedyOriginWideOutside

/-!
# Prime-count amplification with no cutoff on the total number of deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_wide_global (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hi : 0< i) (hw : 8*i≤z-1) (hp : 32*i^2≤p)
    (j : Nat) (f : Nat → Nat)
    (hu : ∀ r∈z.primeFactors,0<f r ∧ originShortTerm p z r≤a (f r*(z-1)))
    (he : (∏ r∈z.primeFactors,f r)*2^j*(p+3*i)≤p*p) :
    2*(i*j)+3<z.primeFactors.card := by
  have hc := h.root_equal hz hs hf hh (k:=0) (by
    intro r hr
    rw [Nat.pow_zero]
    exact (Nat.mem_primeFactors.mp hr).1.one_lt)
  have ha := h.equal_cube hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at ha
  have hv := (h.high_slot (by omega) hs hf hh).1
  have hd : 36≤a z.sqrt := by
    have h₀ : 36≤z.sqrt := Nat.le_sqrt.mpr (by omega)
    have := above (by omega : 1<z.sqrt)
    omega
  have h₁ : (∏ r∈z.primeFactors,originShortTerm p z r)≤
      (∏ r∈z.primeFactors,Q (f r) (z-1))*a (z-1)^z.primeFactors.card := by
    rw [←Finset.prod_const,←Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro r hr
    rw [quot]
    exact (hu r hr).2
  let b := Q 2 (i*(z-1))
  have h₂ : a (z-1)^(2*i)<36^i*b := by
    have h₄ : a z^i≤a (z-1)^i*b := by
      unfold b
      obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z≠0)
      exact h.orbit_round_double hi hp hp hw
    apply Nat.lt_of_mul_lt_mul_right (a:=a (z-1)^i)
    rw [←Nat.pow_add,show 2*i+i=3*i by omega,Nat.pow_mul]
    apply lt_of_lt_of_le (Nat.pow_lt_pow_left ha hi.ne')
    rw [Nat.mul_pow,Nat.mul_assoc,Nat.mul_comm b]
    exact Nat.mul_le_mul_left _ h₄
  have h₃ := h.origin_wide_schedule hz hi j z.primeFactors f (fun r hr=>(hu r hr).1) he
  have h₄ := Nat.mul_le_mul_right (a z) h₃.le
  rw [quot] at h₄
  have h₅ := le_trans (Nat.mul_le_mul_right _ h₄) (le_trans
    (h.origin_sept_lifted hz hs hf hh) h₁)
  rw [Nat.mul_assoc,Nat.mul_assoc] at h₅
  have h₆ := Nat.le_of_mul_le_mul_left h₅ (Finset.prod_pos (fun r hr=>q_pos (hu r hr).1
    (by omega : 0<z-1)))
  rw [←Nat.mul_assoc] at h₆
  rw [←Nat.mul_assoc]
  apply origin_sept_boost (b:=1) _ (by have := step_base_size (by omega : 26≤z);omega)
    (by decide) (by decide) (by omega) h₂ ha
  · simpa only [Nat.one_pow,Nat.mul_one] using
      (Nat.pow_le_pow_left hd (z.primeFactors.card-2))
  simpa only [Nat.one_pow,Nat.one_mul] using h₆

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_wide_global
