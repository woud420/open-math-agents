import A211384Track22FiniteSpanWindowPeak

/-!
# Pricing a list of two-step binary quotients using odd integer shifts
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat} {b i j : Nat}

def SpanFiveSkip (b : Nat) (l : List Nat) :=
  ∀ d∈l, ∀ i∈l, ∀ j∈l, ∀ k∈l, ∀ m∈l, i<d → j< i → k<j → m<k → b*m≤d

def SpanFiveWindow (b x : Nat) := ∃ p r s t u,
  Factor x p ∧ Factor x r ∧ Factor x s ∧ Factor x t ∧ Factor x u ∧
  2<p ∧ p<r ∧ r<s ∧ s<t ∧ t<u ∧ u<b*p

theorem SpanFiveSkip.tail (h : SpanFiveSkip b (d::l)) : SpanFiveSkip b l :=
  fun _ hi _ hj _ hk _ hm _ hu=>h _ (.tail _ hi) _ (.tail _ hj) _ (.tail _ hk)
    _ (.tail _ hm) _ (.tail _ hu)

theorem SpanFiveSkip.charge (h : SpanFiveSkip b (d::i::j::k::l))
    (ho : (d::i::j::k::l).Pairwise (· > ·)) :
    b*spanCharge p l≤spanCharge p (d::i::j::k::l) := by
  induction l generalizing d i j k with
  | nil =>
    rw [spanCharge,Nat.mul_zero]
    exact Nat.zero_le _
  | cons m l ih =>
    have hi := (List.pairwise_cons.mp ho)
    have hj := (List.pairwise_cons.mp hi.2)
    have hk := (List.pairwise_cons.mp hj.2)
    have hm := (List.pairwise_cons.mp hk.2)
    have h₁ := h d (.head _) i (.tail _ (.head _)) j (.tail _ (.tail _ (.head _)))
      k (.tail _ (.tail _ (.tail _ (.head _))))
      m (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
      (hi.1 _ (.head _)) (hj.1 _ (.head _)) (hk.1 _ (.head _)) (hm.1 _ (.head _))
    have h₂ := ih h.tail hi.2
    rw [spanCharge,Nat.mul_add,Nat.mul_left_comm b p,
      show spanCharge p (d::i::j::k::m::l)=d+p*spanCharge p (i::j::k::m::l) by rfl]
    exact Nat.add_le_add h₁ (Nat.mul_le_mul_left p h₂)

theorem SpanFiveSkip.front (h : SpanFiveSkip (((b+1)*p)^4) (d::i::j::k::l))
    (ho : (d::i::j::k::l).Pairwise (· > ·)) :
    p*(b*spanCharge p (i::j::k::l))≤d ∨ p*(b*spanCharge p (j::k::l))≤ i ∨
      p*(b*spanCharge p (k::l))≤j ∨ p*(b*spanCharge p l)≤k := by
  by_contra! he
  have h₁ := span_charge_cut (Nat.not_le_of_lt he.1)
  have h₂ := span_charge_cut (Nat.not_le_of_lt he.2.1)
  have h₃ := span_charge_cut (Nat.not_le_of_lt he.2.2.1)
  have h₄ := span_charge_cut (Nat.not_le_of_lt he.2.2.2)
  have h₅ := h.charge (p:=p) ho
  rw [Nat.pow_succ',Nat.pow_succ',Nat.pow_two,Nat.mul_assoc ((b+1)*p),
    Nat.mul_assoc ((b+1)*p),Nat.mul_assoc ((b+1)*p)] at h₅
  exact Nat.not_lt_of_ge h₅ (Nat.lt_of_lt_of_le h₁ (Nat.mul_le_mul_left _
    (Nat.le_trans h₂.le (Nat.mul_le_mul_left _ (Nat.le_trans h₃.le (Nat.mul_le_mul_left _ h₄.le))))))

end A211384Rounding
#print axioms A211384Rounding.SpanFiveSkip.tail
#print axioms A211384Rounding.SpanFiveSkip.charge
#print axioms A211384Rounding.SpanFiveSkip.front
