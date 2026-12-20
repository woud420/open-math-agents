import A211384Track22FiniteSpanProjectPeak

/-!
# Separation of projected indices from small divisors
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {i j z B : Nat}

def SpanFall (q z : Nat) :=
  Peak 2 q z ∧ 27≤z ∧ Q 2 z*a (z-1)<6*Q 2 (z-1)

def SpanGridPoint (z B i : Nat) := ∃ r, 0<r ∧ r≤2*B ∧
  (r*i=z ∨ r*i=2*z)

theorem SpanGridPoint.separate (h : SpanGridPoint z B i) (h' : SpanGridPoint z B j)
    (hq : 24*B^2≤q) (hl : i<j) : q*i+6*z≤q*j := by
  obtain ⟨r,hr,hr',he⟩ := h
  obtain ⟨s,hs,hs',hf⟩ := h'
  have h₀ := Nat.mul_pos hr hs
  have h₁ := Nat.mul_lt_mul_of_pos_left hl h₀
  rw [Nat.mul_comm r s, Nat.mul_assoc s r,Nat.mul_comm s r,Nat.mul_assoc r s] at h₁
  obtain ⟨t,ht⟩ : ∃ t,r*i=t*z := by
    rcases he with he|he
    · exact ⟨1,by omega⟩
    exact ⟨2,he⟩
  obtain ⟨u,hu⟩ : ∃ u,s*j=u*z := by
    rcases hf with hf|hf
    · exact ⟨1,by omega⟩
    exact ⟨2,hf⟩
  rw [ht,hu,←Nat.mul_assoc,←Nat.mul_assoc] at h₁
  have h₂ := Nat.mul_le_mul_right z (show s*t+1≤r*u from Nat.lt_of_mul_lt_mul_right h₁)
  rw [Nat.succ_mul,Nat.mul_assoc,Nat.mul_assoc,←ht,←hu,
    ←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm s r] at h₂
  have h₃ : 6*(r*s)≤q := by
    have ha := Nat.mul_le_mul hr' hs'
    rw [Nat.mul_mul_mul_comm 2 B 2 B] at ha
    rw [Nat.pow_two] at hq
    omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h₃
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 6,Nat.mul_assoc 6]
  have := Nat.mul_le_mul_left d hl.le
  omega

theorem SpanGridPoint.low (h : SpanGridPoint z B i) (hq : 24*B^2≤q) :
    3*z≤q*i := by
  obtain ⟨r,hr,hr',he⟩ := h
  have h₀ := Nat.le_mul_of_pos_left B (by omega : 0<B)
  rw [Nat.pow_two] at hq
  have := Nat.mul_le_mul_right i (by omega : 3*r≤q)
  rw [Nat.mul_assoc] at this
  omega

theorem SpanFall.low (h : SpanFall q z) (hi : SpanPoint z i) :
    Q 2 (q*i)≤Q 2 z := by
  obtain ⟨hp,_⟩ := h
  obtain ⟨hi,_,r,hr,ho,rfl⟩ := hi
  exact hp.joint_project hr (.inr ho) hi

end A211384Rounding
#print axioms A211384Rounding.SpanGridPoint.separate
#print axioms A211384Rounding.SpanGridPoint.low
#print axioms A211384Rounding.SpanFall.low
