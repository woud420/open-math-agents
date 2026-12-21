import A211384Track22FiniteGreedyOriginWideAll

/-!
# A numerical limit at each bounded prime ratio
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originBelow (p z : Nat) := z.primeFactors.filter fun i=>i<p

theorem Peak.origin_wide_ratio (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (he : ¬EightFactors z)
    (hk : 0<k) (ht : ∀ i∈originBelow p z,p*(z/i)≤k*(z-1)) :
    p+1≤2*k^(originBelow p z).card+5 := by
  let f := fun i=>if i<p then k else 1
  have h₁ : (∏ i∈z.primeFactors,f i)=k^(originBelow p z).card := by
    unfold originBelow f
    rw [←Finset.prod_const,Finset.prod_filter]
  rw [←h₁]
  apply h.origin_wide_all hz hs hf hh he
  intro i hi
  by_cases hi' : i<p
  · rw [show f i=k by simp only [f,if_pos hi']]
    refine ⟨hk,?_⟩
    unfold originShortTerm
    rw [if_neg (by omega)]
    exact term_mono (ht i (Finset.mem_filter.mpr ⟨hi,hi'⟩))
  rw [show f i=1 by simp only [f,if_neg hi'],Nat.one_mul]
  exact ⟨Nat.one_pos,origin_short_last hi (by omega)⟩

theorem Peak.origin_wide_half (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (he : ¬EightFactors z)
    (ht : ∀ i∈z.primeFactors,p≤2*i) :
    p+1≤2*2^(originBelow p z).card+5 ∧ p≤260 ∧ 4≤(originBelow p z).card := by
  obtain ⟨q,r,s,t,u,v,w,o,_,_,hp,_⟩ := h.origin_wide_second hz hs hf hh he
  have h₁ := odd_prime_not_even h.pair.left (by omega)
  have h₂ : ∀ i∈originBelow p z,p*(z/i)≤2*(z-1) := by
    intro i hi
    obtain ⟨hi',hl⟩ := Finset.mem_filter.mp hi
    have h₃ := ht i hi'
    have h₄ := Nat.mul_le_mul_right (z/i) (show p+1≤2*i by omega)
    rw [Nat.succ_mul,Nat.mul_assoc,Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hi').2.1] at h₄
    obtain ⟨h₅,h₆⟩ := tie_mass_div hi'
    have h₇ : 2≤z/i := by
      by_contra! hh'
      have hv := Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hi').2.1
      rw [show z/i=1 by omega,Nat.mul_one] at hv
      have hl : q<r := o.hr
      have hu := o.le o.fp
      have hv' := o.le o.fr
      have hu' := (Nat.mem_primeFactors.mp o.fp).1
      have hr' := (Nat.mem_primeFactors.mp o.fr).1
      have hz' := (Nat.mem_primeFactors.mp hi').1
      rw [hv] at hz'
      have he' := (Nat.prime_dvd_prime_iff_eq hu' hz').mp
        (Nat.mem_primeFactors.mp o.fp).2.1
      have he'' := (Nat.prime_dvd_prime_iff_eq hr' hz').mp
        (Nat.mem_primeFactors.mp o.fr).2.1
      omega
    omega
  have h₈ := h.origin_wide_ratio hz hs hf hh he (by decide : 0<2) h₂
  have h₉ := Finset.card_filter_le z.primeFactors (fun i=>i<p)
  rw [o.card] at h₉
  change (originBelow p z).card≤7 at h₉
  have := Nat.pow_le_pow_right (by decide : 0<2) h₉
  refine ⟨h₈,by omega,?_⟩
  by_contra! hl
  have := Nat.pow_le_pow_right (by decide : 0<2) (show (originBelow p z).card≤3 by omega)
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_wide_ratio
#print axioms A211384Rounding.Peak.origin_wide_half
