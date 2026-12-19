import A211384Track22FiniteEndThirdRows

/-!
# The remaining nearby odd factors, excluding the pair 3 and 5
-/
namespace A211384Rounding

variable {r s t n : Nat}

set_option maxRecDepth 25000 in
set_option maxHeartbeats 6000000 in
theorem end_binary_table :
    6*a 36≤a 15*a 15 ∧ 6*a 54≤a 19*a 19 ∧ 6*a 78≤a 28*a 28 ∧
    6*a 128≤a 40*a 40 ∧ 6*a 248≤a 65*a 65 ∧ 6*a 290≤a 125*a 125 := by decide +kernel

theorem end_binary_data {i : Nat} (hl : 15≤ i) (hu : i≤145) : 6*Q 2 i≤a i := by
  have aux {j k : Nat} (h : 6*a k≤a j*a j) (h₁ : j≤ i) (h₂ : 2*i≤k) : 6*Q 2 i≤a i := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0 < i))
    rw [Nat.mul_assoc,quot]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono h₂))
      (Nat.le_trans h (Nat.mul_le_mul (term_mono h₁) (term_mono h₁)))
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := end_binary_table
  by_cases hh : i≤18
  · exact aux h₁ hl (by omega)
  by_cases hh : i≤27
  · exact aux h₂ (by omega) (by omega)
  by_cases hh : i≤39
  · exact aux h₃ (by omega) (by omega)
  by_cases hh : i≤64
  · exact aux h₄ (by omega) (by omega)
  by_cases hh : i≤124
  · exact aux h₅ (by omega) (by omega)
  exact aux h₆ (by omega) (by omega)

theorem Prior.end_binary_close (h : Prior n) (hr : IsPrime r) (hs : IsPrime s)
    (hl : 3≤r) (hi : r<s) (ht : s<t) (hn : r*(s*t)<n)
    (hu : r*s≤145) (hd : 7≤s) :
    Q 2 (s*t)*Q 2 (r*t)*Q 2 (r*s)*6 ≤ a (r*(s*t)-1) := by
  have h₁ := Nat.mul_lt_mul_of_pos_left ht (by omega : 0<r)
  have h₂ := Nat.mul_lt_mul_of_pos_right hi (by omega : 0<t)
  have h₃ := Nat.mul_le_mul hl hd
  have hf := Nat.mul_lt_mul_of_pos_right (by omega : 2<r) (by omega : 0<s*t)
  have ha := end_binary_data (by omega : 15≤r*s) hu
  rw [Nat.mul_assoc,Nat.mul_comm (Q 2 (r*s))]
  refine Nat.le_trans (Nat.mul_le_mul_left _ ha) ?_
  by_cases he : 2*r≤s
  · have hh := Nat.mul_le_mul_right t he
    rw [Nat.mul_assoc] at hh
    exact Nat.le_trans (tri_disjoint (Nat.le_of_lt h₁) hh (Nat.le_refl _)) (term_mono (by omega))
  have ho := odd_prime_not_even hr hl
  have ho' := odd_prime_not_even hs (by omega)
  have hh : ∃ k, ¬2∣k ∧ 2*s≤k*r ∧ 2*k<s := by
    by_cases hv : 2*s≤3*r
    · exact ⟨3,by decide,hv,by omega⟩
    have hm : s≠9 := by intro h9;subst s;have := hs.factors 3 ⟨3,rfl⟩;omega
    exact ⟨5,by decide,by omega,by omega⟩
  obtain ⟨k,hk,hv,hw⟩ := hh
  have hx := Nat.mul_le_mul_right t hv
  have hy := Nat.mul_lt_mul_of_pos_right hw (by omega : 0<r*t)
  rw [Nat.mul_assoc,Nat.mul_assoc k] at hx
  rw [Nat.mul_assoc,Nat.mul_left_comm s r] at hy
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : r*s≤s*t)))
    (Nat.le_trans (h.end_binary_overlap (by omega) hk hx (by omega)) (term_mono (by omega)))

end A211384Rounding
#print axioms A211384Rounding.end_binary_table
#print axioms A211384Rounding.end_binary_data
#print axioms A211384Rounding.Prior.end_binary_close
