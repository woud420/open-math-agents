import A211384Track22FiniteSpanGridDivisors

/-!
# Cost of a set of projected jumps below the opposite quotient
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B i : Nat} {e : Finset Nat}

def SpanRow (z B i : Nat) :=
  ∃ r, SpanOddDiv z r ∧ r≤B ∧ (r*i=z ∨ r*i=2*z)

theorem SpanRow.grid (h : SpanRow z B i) : SpanGridPoint z B i := by
  obtain ⟨r,hr,hr',he⟩ := h
  have := hr.1
  exact ⟨r,by omega,by omega,he⟩

theorem SpanRow.top (h : SpanRow z B i) (hz : 0<z) : i<z := by
  obtain ⟨r,⟨hr,ho,_⟩,_,he⟩ := h
  have h₀ : 3≤r := by omega
  have := Nat.mul_le_mul_right i h₀
  omega

theorem SpanRow.jump (h : SpanRow z B i) (hp : SpanFall q z) (hq : 24*B^2≤q) :
    a (z-1)*a (q*i-2*z)≤6*a (q*i+4*z) := by
  obtain ⟨r,hr,hr',he⟩ := h
  have hz := hp.2.1
  have h₀ := hr.point (by omega)
  have h₁ := Nat.mul_div_cancel' hr.2.2
  have h₂ : SpanGridPoint z B (z/r) := ⟨r,by have := hr.1;omega,by omega,.inl h₁⟩
  have h₃ := hp.project h₀ (h₂.low hq)
  rcases he with he | he
  · have h₄ : i=z/r := Nat.mul_left_cancel (by have := hr.1;omega : 0<r) (he.trans h₁.symm)
    rw [h₄]
    exact Nat.le_trans h₃.1.le (Nat.mul_le_mul_left _ (term_mono (by omega)))
  have h₄ : i=2*(z/r) := Nat.mul_left_cancel (by have := hr.1;omega : 0<r)
    (by rw [Nat.mul_left_comm r 2,h₁,he])
  rw [h₄]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega))) h₃.2.le

theorem SpanFall.rows (h : SpanFall q z) (hq : 24*B^2≤q) (hb : 2^k≤B)
    (he : ∀ j∈e, SpanRow z B j ∧ j< i)
    (hi : SpanGridPoint z B i) (hi' : i≤z) :
    a (z-1)^e.card*(Q 2 (z-1)^k*a z)≤6^e.card*a (q*i-2*z) := by
  have hz := h.2.1
  induction e using Finset.strongInductionOn generalizing i with
  | _ e ih =>
    by_cases hl : e.Nonempty
    · let m := e.max' hl
      have hm : m∈e := e.max'_mem _
      obtain ⟨hm',hp⟩ := he m hm
      have h₀ := hm'.grid.separate hi hq hp
      have h₁ : ∀ j∈e.erase m, SpanRow z B j ∧ j<m := by
        intro j hj
        obtain ⟨h₂,h₃⟩ := Finset.mem_erase.mp hj
        have h₄ : j≤m := Finset.le_max' e _ h₃
        exact ⟨(he j h₃).1,by omega⟩
      have h₂ := ih (e.erase m) (Finset.erase_ssubset hm) h₁ hm'.grid (by omega)
      rw [← Finset.card_erase_add_one hm,Nat.pow_succ',@Nat.pow_succ' 6,Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_left _ h₂)
      have h₃ := Nat.le_trans (hm'.jump h hq)
        (Nat.mul_le_mul_left _ (term_mono (by omega : q*m+4*z≤q*i-2*z)))
      rw [Nat.mul_left_comm (a (z-1)), Nat.mul_assoc 6, Nat.mul_left_comm 6]
      exact Nat.mul_le_mul_left _ h₃
    rw [Finset.not_nonempty_iff_eq_empty.mp hl,Finset.card_empty,Nat.pow_zero,Nat.pow_zero,Nat.one_mul,Nat.one_mul]
    have h₁ : 2^k*(4*(z-1))≤q*i-2*z := by
      obtain ⟨r,hr,hr',he⟩ := hi
      have h₀ := Nat.mul_le_mul_right i (Nat.mul_le_mul hb hr')
      rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_left_comm B 2] at h₀
      have h₁ := Nat.mul_le_mul_right i hq
      rw [Nat.pow_two,Nat.mul_assoc,Nat.mul_assoc] at h₁
      have h₂ := Nat.mul_le_mul_left (2^k) (show z-1≤r*i by omega)
      have h₃ := Nat.le_mul_of_pos_left (r*i) (Nat.two_pow_pos k)
      rw [Nat.mul_left_comm (2^k)]
      omega
    have h₀ := hi.low hq
    have h₂ := Nat.mul_le_mul_left q hi'
    have h₃ := h.1.before.repeat_odd (by omega : 1<z-1) (by decide : 0<3) (by decide)
      (m:=k) (v:=q*i-2*z) (by change 2^k*(4*(z-1))≤_;omega) (by rw [Nat.mul_assoc];omega)
    exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega))) h₃

end A211384Rounding
#print axioms A211384Rounding.SpanRow.jump
#print axioms A211384Rounding.SpanFall.rows
