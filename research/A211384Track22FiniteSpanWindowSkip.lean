import A211384Track22FiniteSpanWindowBound

/-!
# Charging the tail after three entries to the full list
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat} {b i j : Nat}

theorem SpanSkip.charge (h : SpanSkip b (d::i::j::l))
    (ho : (d::i::j::l).Pairwise (· > ·)) :
    b*spanCharge p l≤spanCharge p (d::i::j::l) := by
  induction l generalizing d i j with
  | nil =>
    rw [spanCharge,Nat.mul_zero]
    exact Nat.zero_le _
  | cons k l ih =>
    have hi := (List.pairwise_cons.mp ho)
    have hj := (List.pairwise_cons.mp hi.2)
    have hk := (List.pairwise_cons.mp hj.2)
    have h₁ := h d (.head _) i (.tail _ (.head _)) j (.tail _ (.tail _ (.head _)))
      k (.tail _ (.tail _ (.tail _ (.head _)))) (hi.1 _ (.head _)) (hj.1 _ (.head _))
      (hk.1 _ (.head _))
    have h₂ := ih h.tail hi.2
    rw [spanCharge,Nat.mul_add,Nat.mul_left_comm b p,show spanCharge p (d::i::j::k::l)=d+p*spanCharge p (i::j::k::l) by rfl]
    exact Nat.add_le_add h₁ (Nat.mul_le_mul_left p h₂)

theorem span_charge_cut (hh : ¬p*(b*spanCharge p l)≤d) :
    spanCharge p (d::l) < (b+1)*p*spanCharge p l := by
  rw [spanCharge,Nat.add_mul,Nat.one_mul,Nat.add_mul (b*p),Nat.mul_assoc b,
    Nat.mul_left_comm b p]
  omega

theorem SpanSkip.front (h : SpanSkip (((b+1)*p)^3) (d::i::j::l))
    (ho : (d::i::j::l).Pairwise (· > ·)) :
    p*(b*spanCharge p (i::j::l))≤d ∨ p*(b*spanCharge p (j::l))≤ i ∨
      p*(b*spanCharge p l)≤j := by
  by_contra! he
  have h₁ := span_charge_cut (Nat.not_le_of_lt he.1)
  have h₂ := span_charge_cut (Nat.not_le_of_lt he.2.1)
  have h₃ := span_charge_cut (Nat.not_le_of_lt he.2.2)
  have h₄ := h.charge (p:=p) ho
  rw [Nat.pow_succ',Nat.pow_two,Nat.mul_assoc ((b+1)*p),Nat.mul_assoc ((b+1)*p)] at h₄
  exact Nat.not_lt_of_ge h₄ (Nat.lt_of_lt_of_le h₁ (Nat.mul_le_mul_left _
    (Nat.le_trans h₂.le (Nat.mul_le_mul_left _ h₃.le))))

end A211384Rounding
#print axioms A211384Rounding.SpanSkip.charge
#print axioms A211384Rounding.span_charge_cut
#print axioms A211384Rounding.SpanSkip.front
