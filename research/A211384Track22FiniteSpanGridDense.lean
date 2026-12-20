import A211384Track22FiniteSpanGridMany

/-!
# Dense odd divisors forced by the binary drop
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z : Nat}

theorem Peak.span_grid_many (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (ht : 3≤t) (hk : 0<k)
    (hkm : k≤m) (hc : (3*(m+1)*k+1)*n<m.choose k)
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (hq : 24*(6^(m*(m+1))*t)^4≤q) :
    ∃ r, t^k<r ∧ SpanNeighbors z r n := by
  obtain ⟨d,he,e,he',hl⟩ := (h.span_grid_bunch hz hs hf hh ht (by omega : 0<m) hd hq).products
    (by omega) hk hkm
  obtain ⟨r,hr,h₀⟩ := A211384Rounding.span_grid_many
    (Nat.pow_pos (by omega : 0<d)) hl (by rw [he'];exact hc)
  exact ⟨r,Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left he (by omega)) hr,h₀⟩

theorem span_dense_pairs (n : Nat) :
    (3*((16*n+2)+1)*2+1)*n<(16*n+2).choose 2 := by
  rw [Nat.choose_two_right,Nat.lt_div_iff_mul_lt (by decide : 0<2),
    show 16*n+2-1=16*n+1 by omega]
  have h₀ : 1≤(16*n+2)*(16*n+1) := Nat.mul_pos (by omega) (by omega)
  have h₁ := Nat.sub_add_cancel h₀
  norm_num
  nlinarith

end A211384Rounding
#print axioms A211384Rounding.Peak.span_grid_many
#print axioms A211384Rounding.span_dense_pairs
