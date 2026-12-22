import A211384Track22ActualAlign

/-!
# Loss before an arbitrary small product
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem power_window (hb : 1 < b) (hx : b^i ≤ x) :
    i ≤ Nat.log b x ∧ b^(Nat.log b x) ≤ x ∧ x < b^(Nat.log b x+1) :=
  ⟨Nat.le_log_of_pow_le hb hx,Nat.pow_log_le_self b
    ((Nat.pow_pos (by omega : 0 < b)).trans_le hx).ne',Nat.lt_pow_succ_log_self hb _⟩

theorem Band.arbitrary (hb : 1 < b) (hi : 1 ≤ i) (hx : b^i ≤ x) (hy : b^i ≤ y)
    (hc : c*a (b^(i+1)) < R b i^(i-1))
    (h : Band b i (Nat.log b x + Nat.log b y)) :
    c*a x*a y < a (x*y) := by
  obtain ⟨hx₁,hx₂,hx₃⟩ := power_window hb hx
  obtain ⟨hy₁,hy₂,hy₃⟩ := power_window hb hy
  have ht := h.product (by omega) hi hx₁ hy₁ hc
  unfold Product at ht
  rw [Nat.pow_add b (Nat.log b x) (Nat.log b y)] at ht
  exact ((Nat.mul_le_mul (Nat.mul_le_mul_left _ (term_mono hx₃.le)) (term_mono hy₃.le)).trans_lt ht).trans_le
    (term_mono (Nat.mul_le_mul hx₂ hy₂))

theorem product_fall (hb : 1 < b) (hi : 1 ≤ i) (hx : b^i ≤ x) (hy : b^i ≤ y)
    (hc : c*a (b^(i+1)) < R b i^(i-1)) (hs : a (x*y) ≤ c*a x*a y) :
    ∃ j, i ≤ j ∧ j+1 < Nat.log b x + Nat.log b y ∧
      b^(j+2) ≤ x*y ∧ Q b (b*(b^j)) < Q b (b^j) := by
  obtain ⟨_,hx₂,_⟩ := power_window hb hx
  obtain ⟨_,hy₂,_⟩ := power_window hb hy
  apply Classical.byContradiction
  intro h
  apply hs.not_gt
  apply Band.arbitrary hb hi hx hy hc
  intro j hj ht
  apply Nat.le_of_not_lt
  intro he
  have hl := Nat.pow_le_pow_right (show 0 < b by omega)
    (show j+2 ≤ Nat.log b x + Nat.log b y by omega)
  rw [Nat.pow_add b (Nat.log b x)] at hl
  exact h ⟨j,hj,ht,hl.trans (Nat.mul_le_mul hx₂ hy₂),by rw [←Nat.pow_succ'];exact he⟩

theorem triple_product (hx : 81 ≤ x) (hy : 81 ≤ y) (hs : a (x*y) ≤ 2*a x*a y) :
    ∃ j, 4 ≤ j ∧ j+1 < Nat.log 3 x + Nat.log 3 y ∧
      3^(j+2) ≤ x*y ∧ Q 3 (3*(3^j)) < Q 3 (3^j) := by
  apply product_fall (by decide : 1 < 3) (by decide : 1 ≤ 4) hx hy _ hs
  rw [R,three_step,show 4+1=5 by rfl,sample_three.2]
  decide

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.Band.arbitrary
#print axioms A211384Rounding.LastFall.product_fall
#print axioms A211384Rounding.LastFall.triple_product
