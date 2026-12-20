import A211384Track22FiniteGreedyOriginDistant

/-!
# The maximal deep suppliers consume at most a fourth root
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originRadius (p s : Nat) := ((2*p+1)^(4*s))^2

theorem origin_product_capacity {l : Finset Nat} {f : Nat → Nat}
    (hc : l.card≤s) (hy : 0<y) (he : ∀ i∈l,f i^(4*s)≤y) : (∏ i∈l,f i)^4≤y := by
  rcases l.eq_empty_or_nonempty with h₁|h₁
  · simp [h₁];exact hy
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image l f h₁
  by_cases hh : 0<f i
  · have hv := Finset.prod_le_prod' hmax
    rw [Finset.prod_const] at hv
    apply le_trans (Nat.pow_le_pow_left (le_trans hv (Nat.pow_le_pow_right hh hc)) _)
    rw [←Nat.pow_mul,Nat.mul_comm]
    exact he i hi
  have hm := Finset.prod_le_prod' hmax
  have h₀ : f i=0 := by omega
  rw [Finset.prod_const,h₀,Nat.zero_pow (Finset.card_pos.mpr h₁)] at hm
  rw [Nat.eq_zero_of_le_zero hm]
  exact Nat.zero_le _

theorem Prior.origin_deep_cost (h : Prior n) (hp : IsPrime p) (hz : 1<z)
    (hn : z≤n) (hc : ¬Nat.Prime z) (he : OriginThin p z d b s) :
    originDeepCost p z d b (originRadius p s)^4≤a (z-1) := by
  apply origin_product_capacity (he.deep _) (positive (by omega))
  intro i hi
  have hj := (Finset.mem_filter.mp hi).1
  exact h.origin_distant hp hz hn hc (origin_deep_row (by omega) hj)
    (Finset.mem_filter.mp hj).2 _

end A211384Rounding
#print axioms A211384Rounding.origin_product_capacity
#print axioms A211384Rounding.Prior.origin_deep_cost
