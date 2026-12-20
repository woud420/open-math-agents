import A211384Track22FiniteSpanWindow

/-!
# Bounding a quotient product by rounding each endpoint to a permissible multiple
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat} {b : Nat}

theorem span_raise (hd : 1<d) (hp : p≠2) (x : Nat) :
    ∃ u, 0<u ∧ (p≠2 ∨ ¬2∣u) ∧ x≤u*d ∧ u*d≤x+1*d ∧ (u*d=d ∨ u*d≤2*x) := by
  let v := x/d
  have h₁ : v*d≤x := Nat.div_mul_le_self _ _
  have h₂ : x<(v+1)*d := (Nat.div_lt_iff_lt_mul (by omega : 0<d)).mp (Nat.lt_succ_self _)
  refine ⟨v+1,Nat.succ_pos _,.inl hp,h₂.le,?_,?_⟩
  · rw [Nat.succ_mul]
    omega
  by_cases he : v=0
  · simp [he]
  have := Nat.le_mul_of_pos_left d (Nat.pos_of_ne_zero he)
  rw [Nat.succ_mul]
  omega

theorem span_raise_two (hd : 1<d) (x : Nat) :
    ∃ u, 0<u ∧ (2≠2 ∨ ¬2∣u) ∧ x≤u*d ∧ u*d≤x+2*d ∧ (u*d=d ∨ u*d≤3*x) := by
  let v := (x+d)/(2*d)
  have h₁ : v*(2*d)≤x+d := Nat.div_mul_le_self _ _
  have h₂ : x+d<(v+1)*(2*d) := (Nat.div_lt_iff_lt_mul
    (by omega : 0<2*d)).mp (Nat.lt_succ_self _)
  rw [Nat.succ_mul] at h₂
  rw [Nat.mul_left_comm v 2] at h₁ h₂
  refine ⟨2*v+1,Nat.succ_pos _,.inr (by omega),?_,?_,?_⟩
  · rw [Nat.succ_mul,Nat.mul_assoc]
    omega
  · rw [Nat.succ_mul,Nat.mul_assoc]
    omega
  by_cases he : v=0
  · simp [he]
  have := Nat.le_mul_of_pos_left d (Nat.pos_of_ne_zero he)
  rw [Nat.succ_mul,Nat.mul_assoc]
  omega

theorem span_raise_prime (hd : 1<d) (he : p=2 ∧ b=2 ∨ p≠2 ∧ b=1) (x : Nat) :
    ∃ u, 0<u ∧ (p≠2 ∨ ¬2∣u) ∧ x≤u*d ∧ u*d≤x+b*d := by
  rcases he with ⟨rfl,rfl⟩ | ⟨hp,rfl⟩
  · obtain ⟨u,hu,h₁,h₂,h₃,_⟩ := span_raise_two hd x
    exact ⟨u,hu,h₁,h₂,h₃⟩
  obtain ⟨u,hu,h₁,h₂,h₃,_⟩ := span_raise hd hp x
  exact ⟨u,hu,h₁,h₂,h₃⟩

end A211384Rounding
#print axioms A211384Rounding.span_raise
#print axioms A211384Rounding.span_raise_two
#print axioms A211384Rounding.span_raise_prime
