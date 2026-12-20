import A211384Track22FiniteSpanSparsePeak

/-!
# Tripling quotients from isolated pairs at any length
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat}

def SpanTripleSparse (l : List Nat) :=
  ∀ d∈l, ∀ i∈l, ∀ j∈l, j< i → i<d → i<3*j → 9*i≤d

def SpanTripleAllow (b : Nat) (l : List Nat) :=
  (∀ i∈l, 1< i ∧ 3*i≤b) ∧ ∀ i∈l, ∀ j∈l, j< i → i<3*j → 9*i≤b

theorem SpanTripleSparse.tail (hs : SpanTripleSparse (d::l)) : SpanTripleSparse l :=
  fun i hi j hj k hk=>hs i (.tail _ hi) j (.tail _ hj) k (.tail _ hk)

theorem SpanTripleSparse.after (hs : SpanTripleSparse (d::l)) (ho : (d::l).Pairwise (· > ·))
    (h₁ : ∀ i∈l, 1< i ∧ 3*i≤d) : SpanTripleAllow d l := by
  refine ⟨h₁,?_⟩
  intro i hi j hj he
  exact hs d (.head _) i (.tail _ hi) j (.tail _ hj) he
    ((List.pairwise_cons.mp ho).1 i hi)

theorem span_sparse_third_one (he : 3*d≤k) (hl : fee 3 l*a 2≤a d) :
    fee 3 (d::l)*a 2≤a k := by
  rw [fee_cons,Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hl) (by rw [quot];exact term_mono he)

theorem Prior.span_sparse_third_two (h : Prior n)
    (hd : 1<d) (hi : m<d) (hh : 9*d≤k) (hn : k<n) (hl : fee 3 l*a 2≤a m) :
    fee 3 (d::m::l)*a 2≤a k := by
  rw [fee_cons,fee_cons,Nat.mul_assoc (Q 3 d),Nat.mul_assoc (Q 3 m)]
  have h₁ := h.scale threePrime hd (by decide : 0<3) (.inl (by decide)) (by omega)
  have h₂ := Nat.mul_le_mul_left (Q 3 m) hl
  rw [quot] at h₂
  exact Nat.le_trans (Nat.mul_le_mul h₁ (Nat.le_trans h₂ (term_mono (by omega : 3*m≤3*d))))
    (by rw [quot];exact term_mono (by omega))

end A211384Rounding
#print axioms A211384Rounding.SpanTripleSparse.tail
#print axioms A211384Rounding.SpanTripleSparse.after
#print axioms A211384Rounding.span_sparse_third_one
#print axioms A211384Rounding.Prior.span_sparse_third_two
