import A211384Track22FiniteSpanArchBudget

/-!
# Transfer one more shifted quotient at each well-separated low center
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b B i j : Nat} {l : Finset Nat}

def SpanArchRow (d b u v : Nat) (l : Finset Nat) :=
  (∀ i∈l,u+2*d≤ i ∧ i≤v ∧ Q 2 i≤b) ∧
  (∀ i∈l,∀ j∈l,i<j → i+2*d≤j)

theorem Prior.span_arch_chain (h : Prior n) (hd : 1<d) (hu : 0<u)
    (hv : u≤v) (hn : 2*v+4*d<n) (hl : SpanArchRow d b u v l) :
    Q 2 d^(l.card+1)*a u≤b^l.card*a (2*v+4*d) := by
  induction l using Finset.strongInductionOn generalizing v with
  | _ l ih =>
    by_cases ht : l.Nonempty
    · let w := l.max' ht
      have hw : w∈l := l.max'_mem _
      obtain ⟨hw₁,hw₂,hw₃⟩ := hl.1 w hw
      have he : SpanArchRow d b u (w-2*d) (l.erase w) := by
        refine ⟨?_,fun i hi j hj=>hl.2 i (Finset.mem_of_mem_erase hi) j
          (Finset.mem_of_mem_erase hj)⟩
        intro i hi
        obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
        have hi' : i≤w := Finset.le_max' _ _ hi
        have := hl.2 i hi w hw (by omega)
        exact ⟨(hl.1 i hi).1,by omega,(hl.1 i hi).2.2⟩
      have h₀ := ih (l.erase w) (Finset.erase_ssubset hw) (by omega) (by omega) he
      obtain ⟨m,hm,ho,hm',hm''⟩ := odd_above (by omega : 0<d) (by omega : 0<w)
      have h₁ := Nat.mul_le_mul_right (a (m*d))
        (h.scale twoPrime hd hm (.inr ho) (by omega))
      rw [quot] at h₁
      have h₂ := Nat.le_trans (term_mono (by omega : 2*(w-2*d)+4*d≤2*w))
        (by have h₀ := Nat.mul_le_mul_right (a w) hw₃;rw [quot] at h₀;exact h₀ :
          a (2*w)≤b*a w)
      have h₃ := Nat.le_trans h₂ (Nat.mul_le_mul_left _ (term_mono hm'))
      have h₄ := Nat.le_trans h₀ (Nat.mul_le_mul_left _ h₃)
      rw [←Finset.card_erase_add_one hw,Nat.pow_succ',Nat.pow_succ b,Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_left _ h₄)
      rw [←Nat.mul_assoc _ b, Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ (Nat.le_trans h₁ (term_mono (by omega)))
    rw [Finset.not_nonempty_iff_eq_empty.mp ht,Finset.card_empty,Nat.pow_zero,Nat.one_mul,Nat.pow_one]
    obtain ⟨m,hm,ho,hm',hm''⟩ := odd_above (by omega : 0<d) hu
    have h₀ := Nat.mul_le_mul_right (a (m*d))
      (h.scale twoPrime hd hm (.inr ho) (by omega))
    rw [quot] at h₀
    exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hm')) (Nat.le_trans h₀ (term_mono (by omega)))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_arch_chain
