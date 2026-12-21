import A211384Track22FiniteGreedyOriginWideCeiling

/-!
# An explicit product inequality and descent using only the prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_wide_bound (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (he : ¬EightFactors z) :
    p+1≤2*(∏ i∈originBelow p z,(p/i+1))+5 := by
  let f := fun i=>if i<p then p/i+1 else 1
  have h₁ : (∏ i∈z.primeFactors,f i)=∏ i∈originBelow p z,(p/i+1) := by
    unfold originBelow f
    rw [Finset.prod_filter]
  rw [←h₁]
  apply h.origin_wide_all hz hs hf hh he
  intro i hi
  by_cases hi' : i<p
  · rw [show f i=p/i+1 by simp only [f,if_pos hi']]
    refine ⟨Nat.succ_pos _,?_⟩
    unfold originShortTerm
    rw [if_neg (by omega)]
    exact term_mono (origin_wide_ceiling (h.origin_wide_size hz hs hf hh he) hi)
  rw [show f i=1 by simp only [f,if_neg hi'],Nat.one_mul]
  exact ⟨Nat.one_pos,origin_short_last hi (by omega)⟩

theorem Peak.origin_wide_product (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (he : ¬EightFactors z) :
    (p-4)*(∏ i∈originBelow p z,i)≤2*(∏ i∈originBelow p z,(p+i)) := by
  have ht := h.origin_wide_bound hz hs hf hh he
  have hv : p-4≤2*(∏ i∈originBelow p z,(p/i+1)) := by omega
  apply le_trans (Nat.mul_le_mul_right _ hv)
  rw [Nat.mul_assoc,←Finset.prod_mul_distrib]
  apply Nat.mul_le_mul_left
  apply Finset.prod_le_prod'
  intro i _
  rw [Nat.succ_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _

theorem Peak.origin_wide_bound_descent (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hn : ¬Nat.Prime z) (he : ¬EightFactors z)
    (hl : 2*(∏ i∈originBelow p z,(p/i+1))+5≤p ∨
       2*(∏ i∈originBelow p z,(p+i))<(p-4)*(∏ i∈originBelow p z,i)) :
    FailedComposite p p z ∧ Earlier (p*p*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  rcases hl with hl|hl
  · exact Nat.not_lt_of_ge hl (h.origin_wide_bound hz hs hf hh he)
  exact Nat.not_le_of_gt hl (h.origin_wide_product hz hs hf hh he)

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_wide_bound
#print axioms A211384Rounding.Peak.origin_wide_product
#print axioms A211384Rounding.Peak.origin_wide_bound_descent
