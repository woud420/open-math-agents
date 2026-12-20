import A211384Track22FiniteGreedyOriginIsolate

/-!
# Four linked denominators or one reduced fraction in the final greedy interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginUnique (p q z B : Nat) :=
  ∃! r : Nat × Nat, r.2≤B ∧ r.1.Coprime r.2 ∧ OriginInterval p q z r.1 r.2

theorem Peak.origin_unique (h : Peak p q z) (hd : lossDiv p q z≤b) (hw : b*b≤slots p q z) :
    OriginUnique p q z b := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz := Nat.zero_lt_of_lt h.base
  refine ⟨(riseNum p q z,lossDiv p q z),⟨hd,
    residual_coprime_pair (q_pos hp (Nat.mul_pos hq hz)),h.origin_interval⟩,?_⟩
  rintro ⟨x,y⟩ ⟨hy,hc,hx⟩
  obtain ⟨rfl,rfl⟩ := h.origin_reduced hx hc (le_trans (Nat.mul_le_mul hy hd) hw)
  rfl

theorem Peak.origin_unique_or_four (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hu : CornerLower p q z u) (hu' : 0<u) (hb : 3≤b)
    (hw : originFourFee z b u*originFourFee z b u≤slots p q z) :
    CornerFour p q z b ∨
      (lossDiv p q z≤originFourFee z b u ∧ OriginUnique p q z (originFourFee z b u)) := by
  rcases lt_or_ge (originFourFee z b u) (lossDiv p q z) with he|he
  · exact .inl (h.origin_four (by omega) hs hf hu hu' hb he)
  exact .inr ⟨he,h.origin_unique he hw⟩

theorem Peak.origin_unique_descent (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hu : CornerLower p q z u) (hu' : 0<u) (hb : 3≤b)
    (hw : originFourFee z b u*originFourFee z b u≤slots p q z)
    (hn : ¬CornerFour p q z b) (he : ¬OriginUnique p q z (originFourFee z b u)) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc (fun hf=>he
    ((h.origin_unique_or_four hz hs hf hu hu' hb hw).resolve_left hn).2)

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_unique
#print axioms A211384Rounding.Peak.origin_unique_or_four
#print axioms A211384Rounding.Peak.origin_unique_descent
