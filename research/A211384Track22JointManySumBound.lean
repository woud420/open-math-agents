import A211384Track22JointManySum

/-!
# Summing the weighted lengths of all active intervals
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A : Nat} {l : List Nat}

theorem many_sum_bound (hl : j+l.length≤30) (hp : 0<p)
    (ha : ∀ i∈l, 0<i ∧ p*i≤A) (hu : p<2^(10000*(k+1)+100)) :
    manySum p m j l A ≤ manySum 1 m j l A +
      (manyBudget m (j+l.length)-manyBudget m j)*(10000*k+10101) := by
  induction l generalizing j with
  | nil => simp [manySum]
  | cons i l ih =>
    obtain ⟨h₁,h₂⟩ := List.forall_mem_cons.mp ha
    rw [List.length_cons] at hl ⊢
    have hv := ih (j:=j+1) (by omega) h₂
    have he := Nat.mul_div_cancel_left i hp
    have hh := five_log_prod (x:=p*i) (by rw [he];exact h₁.1) (Nat.dvd_mul_right ..) hu
    rw [he,Nat.add_assoc] at hh
    have hk := Nat.mul_le_mul_left (manyBudget m (j+1)-manyBudget m j) hh
    rw [Nat.mul_add] at hk
    have h₃ := many_budget_le m (i:=j+1) (j:=j) (by omega) (by omega)
    have h₄ := many_budget_le m (i:=j+1+l.length) (j:=j+1) (by omega) (by omega)
    have he' : manyBudget m (j+(l.length+1))-manyBudget m j=
        (manyBudget m (j+1)-manyBudget m j)+(manyBudget m (j+1+l.length)-manyBudget m (j+1)) := by
      rw [show j+(l.length+1)=j+1+l.length by omega]
      omega
    rw [manySum.eq_2,manySum.eq_2,Nat.min_eq_right h₁.2,Nat.one_mul,
      Nat.min_eq_right (Nat.le_trans (Nat.le_mul_of_pos_left i hp) h₁.2),he',Nat.add_mul]
    omega

theorem many_sum_final (hl : l.length≤30) (hp : 0<p) (hk : 1000000≤k)
    (ha : ∀ i∈l, 0<i ∧ p*i≤A) (hu : p<2^(10000*(k+1)+100))
    (hc : 10000*i+manySum 1 m 0 l A ≤ manySum p m 0 l A) : i≤9971*manyScale*k := by
  have hs := many_sum_bound (m:=m) (j:=0) (by simpa) hp ha hu
  have ht := (many_budget m hl).1
  rw [Nat.zero_add] at hs
  have hv := Nat.mul_le_mul_right (10000*k+10101) (Nat.le_trans
    (Nat.sub_le (manyBudget m l.length) (manyBudget m 0)) ht)
  have hh : 9970*manyScale*(10000*k+10101)≤10000*(9971*manyScale*k) := by
    rw [Nat.mul_comm 9970, Nat.mul_comm 9971, Nat.mul_assoc, Nat.mul_assoc manyScale,
      Nat.mul_left_comm 10000]
    clear hl hp ha hu hc hs ht hv
    exact Nat.mul_le_mul_left manyScale (show 9970*(10000*k+10101)≤10000*(9971*k) by omega)
  omega

end A211384Rounding
#print axioms A211384Rounding.many_sum_bound
#print axioms A211384Rounding.many_sum_final
