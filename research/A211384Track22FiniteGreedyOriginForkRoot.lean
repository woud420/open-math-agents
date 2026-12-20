import A211384Track22FiniteGreedyOriginForkBudget

/-!
# The earlier comparison bounds credits on the entire grid below a hot tip
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_tip_ratio (h : Peak p p z) (ho : z.primeFactors.card≤s)
    (hc : 0<c) (hi : i∈originTips p z m c) (hl : 1< i) (hb : 0<b)
    (hm : ∀ j∈originLocal p i k,OriginMinor (p*p*z) (p*p*j) b) :
    OriginRatio (faceDebit p p z) (faceCredit p p z) (originLocal p i k)
      (originSidePurse p i k*originLocalFee p z b k s) := by
  have hp := h.pair.left.large
  have hp' := Nat.zero_lt_of_lt hp
  have hz := Nat.zero_lt_of_lt h.base
  have hi' := (origin_hot_row hp' hz hc (Finset.mem_filter.mp hi).1).1
  have hh := h.before _ _ _ h.pair hl
    (Nat.mul_lt_mul_of_pos_left hi'.2.1 (Nat.mul_pos hp' hp'))
  have he : 0<originUpperProduct p (originLocal p i k) :=
    Finset.prod_pos fun j hj=>mul_pos_of_step (Nat.mul_pos (Nat.mul_pos hp' hp')
      (origin_spread_row h.pair.left hz hc hi hj).1.1)
  have hv := Nat.le_of_dvd (Nat.mul_pos he (origin_side_purse_pos hp' hi'.1 k))
    (origin_local_upper h.pair.left hi'.1 k)
  have hu : ∀ j∈originLocal p i k,
      multiplier (p*p*j)≤faceCredit p p z j*b^((p*p*z).log2+1) := by
    intro j hj
    obtain ⟨hj',h₀⟩ := origin_spread_row h.pair.left hz hc hi hj
    exact Nat.le_of_dvd (Nat.mul_pos (face_credit_pos hp' hp' hj'.1) (Nat.pow_pos hb))
      (origin_credit_on_row hp' hp hz hj' hb (hm j hj) h₀)
  have ht := Finset.prod_le_prod' hu
  rw [Finset.prod_mul_distrib,Finset.prod_const] at ht
  have hk := Nat.pow_le_pow_right (Nat.pow_pos hb (n:=(p*p*z).log2+1))
    (origin_local_count hz hi' ho p k)
  apply le_trans (h.origin_local_lower hi' k) (le_trans hh (le_trans hv _))
  rw [Nat.mul_comm (originUpperProduct ..),Nat.mul_assoc,Nat.mul_comm (originLocalFee ..)]
  exact Nat.mul_le_mul_left _ (le_trans ht (Nat.mul_le_mul_left _ hk))


theorem origin_tip_large (hp : 0<p) (hz : 0<z) (ho : z.primeFactors.card≤s)
    (hv : originRadius p (s*s)≤z) (hi : i∈originTips p z (originRadius p s) c) :
    1< i := by
  have hl := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
  have hu := origin_layer_near hp hz ho hl
  have hx := (origin_layer_row hz hl).1
  by_contra! h
  rw [show i=1 by omega,Nat.div_one] at hu
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_tip_ratio
#print axioms A211384Rounding.origin_tip_large
