import A211384Track22FiniteGreedyOriginRectifyDuo

/-!
# Independent private collision charges at every pair of distinct prime directions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginRectTrace (p q z b d k : Nat) (l : Finset Nat) :=
  l⊆primeRows z ∧ 2≤l.card ∧
    ∀ i∈l,originWeight z d k i<originRectPrivate p q z b l i ∧
      ∀ t,IsPrime t → t∣originRectPrivate p q z b l i →
        OriginQuadPair p q z b t l i ∨ OriginQuadPair q p z b t l i

theorem Peak.origin_rect_rate (h : Peak p q z) (hz : 129≤z) (hn : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hb : 72≤jointBits z) (hp : p≤z) (hq : q≤z)
    (hk : (2*z^k)^2≤a (z-1)) :
    ∃ l,OriginRectSet p q z (originRateCut z) (originRate z) k l := by
  have hp' := Nat.zero_lt_of_lt h.pair.left.large
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  have hu := h.before.origin_quad_price hp hq hz
    (Nat.le_mul_of_pos_left z (Nat.mul_pos hp' hq')) h.base hb
  have he : 0<originRate z := Nat.two_pow_pos _
  apply h.origin_rect (by omega) hn hs hf he
  apply le_trans _ (Nat.le_mul_of_pos_left _ he)
  have hx := origin_product_le hk hu
  rw [Nat.mul_assoc 2,←Nat.mul_assoc (z^k),Nat.mul_comm (z^k)] at hx
  unfold originQuadBill
  omega

theorem Peak.origin_rect_descent (h : Peak p q z) (hz : 129≤z) (hn : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p q z+1))
    (hb : 72≤jointBits z) (hp : p≤z) (hq : q≤z) (hk : (2*z^k)^2≤a (z-1))
    (hne : p≠q)
    (he : ∀ l,¬OriginRectTrace p q z (originRateCut z) (originRate z) k l) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  obtain ⟨l,hl⟩ := h.origin_rect_rate hz hn hs hf hh hb hp hq hk
  exact he l ⟨hl.1,hl.2.1,fun _ hi=>⟨hl.large (Nat.zero_lt_of_lt h.pair.left.large) h.pair.right
    (Nat.zero_lt_of_lt h.base) hi,fun _ ht=>origin_rect_duo h.pair.left h.pair.right hne
      (Nat.zero_lt_of_lt h.base) hl.1 hi ht⟩⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_rect_descent
#print axioms A211384Rounding.Peak.origin_rect_rate
