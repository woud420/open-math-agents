import A211384Track22FiniteTieFreeQuotient

/-!
# Paying for an earlier sequence value from a fixed power of the index ratio
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_long_gap (b k : Nat) :
    ∃ w, ∀ n d v y, Prior n → 0<y → w≤d → d*y^24≤(12*v)^24 → v<n →
      b*d^k*a y≤a v ∧ y≤v := by
  obtain ⟨m,hm⟩ := prior_ratio_large (b*12^(24*k)) (24*k)
  refine ⟨(12*(m+1))^24+1,?_⟩
  intro n d v y h hy hw hd hn
  have hh : (m+1)*y≤v := by
    apply Nat.le_of_not_lt
    intro hh
    have hi := Nat.pow_le_pow_left (Nat.mul_le_mul_left 12 (Nat.le_of_lt hh)) 24
    rw [←Nat.mul_assoc,Nat.mul_pow (12*(m+1))] at hi
    exact Nat.not_lt_of_ge (Nat.le_trans hd hi)
      (Nat.mul_lt_mul_of_pos_right hw (Nat.pow_pos hy))
  rw [Nat.succ_mul] at hh
  refine ⟨?_,by omega⟩
  have hf := hm n v y h hy (by omega) hn
  have ht := Nat.pow_le_pow_left hd k
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_pow] at ht
  have ha := Nat.mul_le_mul_right (a y) (Nat.mul_le_mul_left b ht)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hy (n:=24*k))
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans ha
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hf))

theorem Prior.tie_rectangle (h : Prior n) (hw : 0<w) (hi : 0< i)
    (hn : 6*w*i<n) : a w*a i≤3*a (6*w*i) := by
  have hv := Nat.mul_le_mul_right i (by omega : 2*w+1≤3*w)
  have ht : (2*w+1)*(i*2)≤6*w*i := by
    rw [←Nat.mul_assoc,show 6*w*i=(3*w*i)*2 by ring]
    exact Nat.mul_le_mul_right _ hv
  have hh := h.product (by omega : 0<2*w+1) hi (by decide : 1<2) (.inl (by omega)) (by omega)
  apply Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : w≤(2*w+1)*2))
    (term_mono (by omega : i≤ i*2)))
  rw [Nat.mul_comm 3]
  exact Nat.le_trans hh (Nat.mul_le_mul (term_mono ht) (by decide))

end A211384Rounding
#print axioms A211384Rounding.tie_long_gap
#print axioms A211384Rounding.Prior.tie_rectangle
