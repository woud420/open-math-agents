import A211384Track22FiniteSpanLoadHigh

/-!
# A finite overlap condition for arbitrarily many binary factors
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat}

/-- When a pair of adjacent quotients overlap, it is separated from its
predecessor by at least a factor of six. -/
def SpanSparse (l : List Nat) :=
  ∀ d∈l, ∀ i∈l, ∀ j∈l, j< i → i<d → i<2*j → 6*i≤d

def SpanPair (b i j : Nat) := 2*j≤ i ∨ 6*i≤b ∨ (2*i≤3*j ∧ 6*j≤b)

def SpanAllow (b : Nat) (l : List Nat) :=
  (∀ i∈l, 1< i ∧ 2*i≤b) ∧ ∀ i∈l, ∀ j∈l, j< i → SpanPair b i j

theorem SpanSparse.tail (hs : SpanSparse (d::l)) : SpanSparse l :=
  fun i hi j hj k hk=>hs i (.tail _ hi) j (.tail _ hj) k (.tail _ hk)

theorem SpanSparse.after (hs : SpanSparse (d::l)) (ho : (d::l).Pairwise (· > ·))
    (h₁ : ∀ i∈l, 1< i ∧ 2*i≤d) : SpanAllow d l := by
  refine ⟨h₁,?_⟩
  intro i hi j hj he
  have h₂ := hs d (.head _) i (.tail _ hi) j (.tail _ hj) he
    ((List.pairwise_cons.mp ho).1 i hi)
  unfold SpanPair
  omega

theorem span_sparse_one (he : 2*d≤k) (hl : fee 2 l*a 2≤a d) :
    fee 2 (d::l)*a 2≤a k := by
  rw [fee_cons,Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hl) (by rw [quot];exact term_mono he)

theorem Prior.span_sparse_two (h : Prior n)
    (hd : 1<d) (hm : 1<m) (hi : m<d) (he : d<2*m)
    (hh : SpanPair k d m) (hn : k<n) (hl : fee 2 l*a 2≤a m) :
    fee 2 (d::m::l)*a 2≤a k := by
  rw [fee_cons,fee_cons,Nat.mul_assoc (Q 2 d),Nat.mul_assoc (Q 2 m)]
  rcases hh with hh|hh|⟨hh,hh'⟩
  · omega
  · have h₁ := h.scale twoPrime hd (by decide : 0<3) (.inr (by decide)) (by omega)
    have h₂ := Nat.mul_le_mul_left (Q 2 m) hl
    rw [quot] at h₂
    exact Nat.le_trans (Nat.mul_le_mul h₁ (Nat.le_trans h₂ (term_mono (by omega : 2*m≤3*d))))
      (by rw [quot];exact term_mono (by omega))
  have h₁ := h.scale twoPrime hm (by decide : 0<3) (.inr (by decide)) (by omega)
  have h₂ := Nat.mul_le_mul_left (Q 2 d) (Nat.le_trans hl (term_mono hi.le))
  rw [quot] at h₂
  rw [Nat.mul_left_comm]
  exact Nat.le_trans (Nat.mul_le_mul h₁ (Nat.le_trans h₂ (term_mono hh)))
    (by rw [quot];exact term_mono (by omega))

end A211384Rounding
#print axioms A211384Rounding.SpanSparse.tail
#print axioms A211384Rounding.SpanSparse.after
#print axioms A211384Rounding.span_sparse_one
#print axioms A211384Rounding.Prior.span_sparse_two
