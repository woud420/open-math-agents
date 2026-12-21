import A211384Track22FiniteGreedyOriginWidePack

/-!
# At least two prime divisors strictly below the repeated side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem OriginSept.wide_first (o : OriginSept z q r s t u v w)
    (hl : q<p) (hr : p≤r) :
    (∏ i∈z.primeFactors,originShortTerm p z i)≤a (p*(z/q))*a (z-1)^6 := by
  have h₁ := o.hs
  have h₂ := o.ht
  have h₃ := o.hu
  have h₄ := o.hv
  have h₅ := o.hw
  rw [←Finset.mul_prod_erase _ _ o.fp,show originShortTerm p z q=a (p*(z/q)) by
    unfold originShortTerm;rw [if_neg (by omega)],show 6=(z.primeFactors.erase q).card by
    rw [Finset.card_erase_of_mem o.fp,o.card],←Finset.prod_const]
  apply Nat.mul_le_mul_left
  apply Finset.prod_le_prod'
  intro i hi
  obtain ⟨hi',hh⟩ := Finset.mem_erase.mp hi
  apply origin_short_last hh
  simp only [o.hset,Finset.mem_insert,Finset.mem_singleton] at hh
  omega

theorem Peak.origin_wide_second (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (he : ¬EightFactors z) :
    ∃ q r s t u v w,OriginSept z q r s t u v w ∧ 11≤q ∧ r<p ∧ 23≤p ∧
      u≤q*q ∧ ¬OriginTailRoom q t u v w := by
  obtain ⟨q,r,s,t,u,v,w,o,hq,hp,hu,hw⟩ := h.origin_seven_away hz hs hf hh he
  have ht := h.origin_nineteen hz hs hf hh he
  refine ⟨q,r,s,t,u,v,w,o,hq,?_,ht,hu,hw⟩
  by_contra! hr
  have h₁ := h.origin_wide_price hz hs hf hh o.card (by omega) (o.wide_first hp hr)
  have h₂ := Nat.mul_le_mul_left p (Nat.mul_le_mul_right (z/q) hq)
  rwa [Nat.mul_div_cancel' (Nat.mem_primeFactors.mp o.fp).2.1,Nat.mul_left_comm,
    show (11*(p*(z/q))≤p*z)=False by exact eq_false (Nat.not_le_of_lt h₁)] at h₂

theorem Peak.origin_wide_second_descent (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hn : ¬Nat.Prime z) (he : ¬EightFactors z)
    (hl : ∀ q∈z.primeFactors,∀ r∈z.primeFactors,q<r → p≤r) :
    FailedComposite p p z ∧ Earlier (p*p*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  obtain ⟨q,r,s,t,u,v,w,o,_,hr,_⟩ := h.origin_wide_second hz hs hf hh he
  exact Nat.not_le_of_gt hr (hl q o.fp r o.fr o.hr)

end A211384Rounding
#print axioms A211384Rounding.OriginSept.wide_first
#print axioms A211384Rounding.Peak.origin_wide_second
#print axioms A211384Rounding.Peak.origin_wide_second_descent
