import A211384Track22FiniteSpanGridFast

/-!
# An explicit square-root logarithm estimate for the other prime
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z : Nat}

theorem Peak.span_grid_square_log (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (hk : 0<k)
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hl : z≤6^(k*k)) :
    q<24*6^(8*k) := by
  have ht : 3≤6^k :=
    Nat.le_trans (by decide : 3≤6^1) (Nat.pow_le_pow_right (by decide) hk)
  rw [Nat.pow_mul] at hl
  apply Nat.lt_of_not_ge
  intro hu
  apply Nat.not_lt_of_ge (h.span_grid_fast hz hs hf hh ht hl _) hd
  rw [←Nat.pow_add,←Nat.pow_mul,show (k+k)*4=8*k by omega]
  exact hu

theorem Peak.span_grid_sqrt (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) :
    ∃ k, 0<k ∧ 6^((k-1)*(k-1))<z ∧ z≤6^(k*k) ∧ q<24*6^(8*k) := by
  classical
  have he : ∃ k, z≤6^(k*k) := by
    have hv := Nat.lt_log2_self (n:=z)
    have hu := Nat.pow_le_pow_left (by decide : 2≤6) (z.log2+1)
    have hw := Nat.le_mul_of_pos_left (z.log2+1) (by omega : 0<z.log2+1)
    exact ⟨z.log2+1,Nat.le_trans (Nat.le_trans hv.le hu) (Nat.pow_le_pow_right (by decide) hw)⟩
  have h₀ := Nat.find_spec he
  have hk : 0<Nat.find he := by
    by_contra! hy
    rw [show Nat.find he=0 by omega] at h₀
    simp at h₀
    omega
  exact ⟨_,hk,Nat.lt_of_not_ge (Nat.find_min he (by omega : Nat.find he-1<Nat.find he)),
    h₀,h.span_grid_square_log hz hs hf hh hk hd h₀⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.span_grid_square_log
#print axioms A211384Rounding.Peak.span_grid_sqrt
