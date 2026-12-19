import A211384Track22SpanMinimal

/-!
# Following a quotient decrease to a short earlier increase
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem first_below (hx : x<i) (hi : Q r i<Q r x) :
    ∃ j, x<j ∧ j≤i ∧ Q r j<Q r x ∧ Q r x≤Q r (j-1) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hh : Q r x≤Q r (i-1)
    · exact ⟨i,hx,Nat.le_refl _,hi,hh⟩
    have hl : x<i-1 := by
      have : x≠i-1 := fun he=>hh (by rw [he];exact Nat.le_refl _)
      omega
    obtain ⟨j,hj,hv,hq,hb⟩ := ih (i-1) (by omega) hl (by omega)
    exact ⟨j,hj,by omega,hq,hb⟩

theorem first_below_nonunit (hr : 1<r) (hx : 1<x) (hi : Q r i<Q r x)
    (hl : r*x≤i) (hb : Q r x≤Q r (i-1)) :
    ¬IsPrime i ∧ a (i-1)+1<a i := by
  have ht := lt_index hr (by omega : 0<x)
  have hd := Nat.le_mul_of_pos_right (Q r x) (positive (by omega : 0<x))
  rw [quot] at hd
  have hc : a i≠a (i-1)+1 := fun hu=>Nat.not_le_of_lt hi
    (unit_carry (by omega) (by omega) hu (Nat.le_trans hd (term_mono hl)) hb)
  have := gap (by omega : i-1≤i)
  exact ⟨fun hp=>hc (prime_step hp (by omega)),by omega⟩


theorem first_below_cost (hr : 1<r) (hi : 3≤i) (hl : Q r i<b)
    (hb : b≤Q r (i-1)) :
    b*a (i-1)+r≤Q r i*a i ∧
    (b-Q r i)*multiplier i<b ∧ ¬residual b (Q r i)∣multiplier i := by
  have hg := gap (Nat.mul_le_mul_left r (by omega : i-1≤i))
  rw [Nat.mul_sub,Nat.mul_one] at hg
  have ha := Nat.mul_le_mul_right (a (i-1)) hb
  rw [quot,Nat.mul_sub,Nat.mul_one] at ha
  have h₀ := Nat.le_mul_of_pos_right r (by omega : 0<i)
  have hh : b*a (i-1)+r≤Q r i*a i := by rw [quot];omega
  have hv := Nat.mul_le_mul_left b (step_le hi)
  rw [Nat.mul_add] at hv
  refine ⟨hh,?_,fun hd=>Nat.not_le_of_lt (level_prev (by omega : 0<r) hi hl hd) hb⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=modulus i)
  rw [Nat.mul_assoc,multiplier_eq (by omega : 0<i),Nat.sub_mul]
  have := Nat.mul_le_mul_right (a i) (Nat.le_of_lt hl)
  omega

theorem first_below_paid (hr : 1<r) (hx : 1<x) (hy : x<i) (hi : Q r i<Q r x) :
    ∃ j, x<j ∧ j≤i ∧ Q r j<Q r x ∧ Q r x≤Q r (j-1) ∧
      (Q r x-Q r j)*multiplier j<Q r x ∧
      ¬residual (Q r x) (Q r j)∣multiplier j ∧
      (j<r*x ∨ ¬IsPrime j ∧ a (j-1)+1<a j) := by
  obtain ⟨j,hj,hv,hq,hb⟩ := first_below hy hi
  have hh := first_below_cost hr (by omega) hq hb
  exact ⟨j,hj,hv,hq,hb,hh.2.1,hh.2.2,Classical.or_iff_not_imp_left.mpr fun hu=>
    first_below_nonunit hr hx hq (by omega) hb⟩

end A211384Rounding
#print axioms A211384Rounding.first_below
#print axioms A211384Rounding.first_below_nonunit
#print axioms A211384Rounding.first_below_cost
#print axioms A211384Rounding.first_below_paid
