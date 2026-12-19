import A211384Track22JointManySegmentSmall

/-!
# Per-interval estimates with either a full or a shortened array of centers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A H : Nat} {l : List Nat}

theorem ManyLayout.cost (h : ManyLayout b p A l m) (hn : Prior n) (hh : 2*A<n)
    (hd : HighAt A d) (hb : 0<b) (hx : 1<x) (hy : x≤y) (ht : 10^10≤y)
    (ha : y≤A) (hi : i≤manyCount p l y) (hj : j≤manyCount 1 l y)
    (hu : j<i) (hw : i≤30) :
    ManyCost A b (Q 2 d) x y (manyWeight m i j) := by
  have hf := hn.five_table hh hb hd
  have hs := h.centers i j y ht ha hi hj hu
  by_cases he : m%3=1 ∧ i≤2
  · obtain ⟨hl,he'⟩ := many_short_check he.1 he.2 hu
    rw [he']
    apply hf.many hb hx hy ht ha _ (by omega) (by omega)
    rcases hs with ⟨hc,_⟩|⟨hc,_⟩
    · rw [←hl];exact hc hw
    exact hc he.1 he.2
  simp only [manyWeight,he,if_false]
  rcases hs with ⟨hc,s,hs,hs'⟩|⟨_,s,hs,hs'⟩
  · apply ManyCost.weaken _ (Nat.le_max_left ..)
    have h₁ := hf.many hb hx hy ht ha (hc hw) (by omega) (by omega)
    split
    · exact h₁
    next hz =>
      apply h₁.min
      have h₂ : manyDepth m i j≤i+j+1 := Nat.sub_le ..
      exact hs.segment hn hh hd.best hb hx hy ha (by omega : 1≤manyDepth m i j)
        hs' (by omega)
  apply ManyCost.weaken _ (Nat.le_max_right ..)
  exact hs.segment hn hh hd.best hb hx hy ha (by omega : 1≤i+j+1) hs' (by omega)

theorem ManyLayout.segment (h : ManyLayout b p A l m) (hn : Prior n) (hh : 2*A<n)
    (hd : HighAt A d) (hb : 0<b) (hx : 1<x) (hy : x≤y) (ht : 10^10≤y)
    (ha : y≤A) (hi : i≤manyCount p l y) (hj : j≤manyCount 1 l y)
    (hu : j≤i) (hw : i≤30) :
    ∃ k, ManyCharge A (manyBase b (Q 2 d)) (a y^(i-j)) (a x^(i-j)) k (i-j) ∧
      10000*k≤(manyBudget m i-manyBudget m j)*(y.log2-x.log2) := by
  by_cases he : i=j
  · subst j
    rw [Nat.sub_self,Nat.sub_self,Nat.pow_zero,Nat.pow_zero]
    exact ⟨0,⟨[],by simp,by simp,by simp [fee_nil]⟩,by omega⟩
  obtain ⟨k,hk,hv⟩ := h.cost hn hh hd hb hx hy ht ha hi hj (by omega) hw
  refine ⟨(i-j)*k,by simpa only [Nat.mul_one] using hk.scale (i-j),?_⟩
  have hh' := Nat.mul_le_mul_left (i-j) hv
  rw [Nat.mul_left_comm (i-j) 10000,←Nat.mul_assoc (i-j) (manyWeight ..)] at hh'
  exact Nat.le_trans hh' (Nat.mul_le_mul_right _ (many_budget_cost m hw (by omega)))

end A211384Rounding
#print axioms A211384Rounding.ManyLayout.cost
#print axioms A211384Rounding.ManyLayout.segment
