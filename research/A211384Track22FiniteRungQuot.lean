import A211384Track22FiniteRungLocal

/-!
# Direct quotient lengths after prime deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem rung_quot_local (hz : 0<z) (hu : 0<u) (hw : 0<w)
    (h : ∀ b, RungCover z (u*w) b → modulus (u*w*z)∣b)
    (hh : 2^k*a (w*z)<modulus (u*w*z)) (ht : 2≤t) (hs : ∀ s∈z.primeFactors, t<s) :
    ∃ s∈z.primeFactors, k^2*(t-1)<((Q u (w*(z/s))).log2+1)^2*s^3 := by
  let L := fun s=> (Q u (w*(z/s))).log2+1
  have he := h _ (rung_cost_cover u w z hz)
  have hv := Nat.mul_pos (Finset.prod_pos (s:=z.primeFactors)
    (fun _ hs=>q_pos hu (Nat.mul_pos hw (tie_mass_div hs).1))) (positive (Nat.mul_pos hw hz))
  have hl := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hh (Nat.le_of_dvd hv he))
  have hm : k<∑ s∈z.primeFactors,L s := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [←Finset.prod_pow_eq_pow_sum]
    exact Nat.lt_of_lt_of_le hl (Finset.prod_le_prod' (fun _ _=>Nat.lt_log2_self.le))
  by_contra! hf
  have hb := tie_mass_tail (s:=z.primeFactors) (f:=L)
    hf (fun _ hs=>(Nat.mem_primeFactors.mp hs).1) ht hs
  exact Nat.not_lt_of_ge hb (Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_left hm (by decide : 2≠0)) (by omega))

theorem Peak.rung_quot_side (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p)
    (hk : 9*multiplier (p*q*z)^2*2^k≤a (z-1)^3)
    (ht : 2≤t) (hl : ∀ s∈z.primeFactors, t<s) :
    ∃ s∈z.primeFactors, k^2*(t-1)<((Q p (z/s)).log2+1)^2*s^3 := by
  obtain ⟨ha,hb,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have hu := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hk
    (h.rung_product hz hs hf hh hp).2.1)
  have hv := Nat.mul_lt_mul_of_pos_right hu (positive (by omega : 0<z))
  rw [quot,hb] at hv
  have hh' : ∀ b, RungCover z (p*1) b → modulus (p*1*z)∣b := by
    intro b he
    rw [Nat.mul_one] at he ⊢
    rw [←hb]
    exact he.one h.pair.left ha hb
  simpa only [Nat.one_mul] using rung_quot_local (by omega) (by omega) (by decide) hh'
    (k:=k) (by rwa [Nat.mul_one,Nat.one_mul]) ht hl

end A211384Rounding
#print axioms A211384Rounding.rung_quot_local
#print axioms A211384Rounding.Peak.rung_quot_side
