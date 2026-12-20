import A211384Track22FiniteSpanGridSparse

/-!
# Any prescribed number of odd prime factors in a fixed multiplicative interval
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z : Nat}

theorem SpanBurst.bunch (h : SpanBurst z t (6^(k*(k+1))*t)) (ht : 0<t) (hk : 0<k) :
    SpanBunch z t k (6^(k+1)) := by
  obtain ⟨l,ho,hl,p,hp,h₀⟩ := h
  have h₁ : k*(k+1)<l.length := by
    by_contra! h₁
    exact Nat.not_lt_of_ge (Nat.le_trans (hl _ hp).2.2
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h₁))) h₀
  let m := (l.length-1)/k
  have h₂ : m*k<l.length := by
    have h₃ := Nat.div_mul_le_self (l.length-1) k
    unfold m
    omega
  have h₃ : k+1≤m := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    rw [Nat.mul_comm]
    omega
  have h₄ : l.length≤(k+1)*m := by
    have h₅ : l.length-1<k*(m+1) := Nat.lt_mul_div_succ _ hk
    rw [Nat.mul_succ] at h₅
    rw [Nat.succ_mul]
    omega
  by_contra hs
  obtain ⟨r,hr,h₅⟩ := span_grid_sparse ht ho (fun i hi=>⟨(hl i hi).1,(hl i hi).2.1⟩)
    (Nat.pow_pos (by decide)) hs h₂
  rw [←Nat.pow_mul] at h₅
  exact Nat.not_lt_of_ge (Nat.le_trans (hl r hr).2.2
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h₄))) h₅

theorem Peak.span_grid_bunch (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (ht : 3≤t) (hk : 0<k)
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (hq : 24*(6^(k*(k+1))*t)^4≤q) :
    SpanBunch z t k (6^(k+1)) := by
  have hb := Nat.le_mul_of_pos_left t (Nat.pow_pos (n:=k*(k+1)) (by decide : 0<6))
  exact (h.span_grid_burst hz hs hf hh ht hb hd hq).bunch (by omega) hk

end A211384Rounding
#print axioms A211384Rounding.SpanBurst.bunch
#print axioms A211384Rounding.Peak.span_grid_bunch
