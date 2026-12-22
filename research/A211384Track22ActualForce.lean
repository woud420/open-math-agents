import A211384Track22ActualLong
import A211384Track22ActualFlat

/-!
# The low ratio forces a large relative jump at the last crossing
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem Passage.crosses (h : Passage b c i l r k j)
    (hb : 1 < b) (hi : 2 ≤ i) :
    ∃ t, b^k < t ∧ t ≤ b^j ∧ Exit b (b^j) (R b j+1) t ∧
      R b j^(k-2) < c*a t ∧
      a t+a b ≤ (R b j+1)*(a t-a (t-1)) ∧ a t < (R b j+1)*modulus t := by
  have hl := h.starts
  have hk := Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ k by omega)
  rw [Nat.pow_one] at hk
  have hh := h.left.trans (h.separated.trans h.right.le)
  have hv := Nat.pow_le_pow_right (show 0 < b by omega) hh
  obtain ⟨t,ht,g⟩ := exists_exit (hb.trans_le hk) hv
    (show R b j+1 ≤ Q b (b^k) from h.high) (Nat.lt_succ_self _)
  have ha := g.low t le_rfl g.upto
  refine ⟨t,ht,g.upto,g,?_,crossing_step (by omega) (by omega) g.high ha,
    crossing_limit (by omega) (by omega) g.high ha⟩
  have hp : b^(k+1) ≤ b*t := by rw [Nat.pow_succ'];exact Nat.mul_le_mul_left _ ht.le
  have hs := (term_mono hp).trans ((quot b t).symm.le.trans
    (Nat.mul_le_mul_right _ (show Q b t ≤ R b j by omega)))
  have hc := h.price.trans_le (Nat.mul_le_mul_left c hs)
  rw [show k-1=k-2+1 by omega,Nat.pow_succ',Nat.mul_left_comm c] at hc
  exact Nat.lt_of_mul_lt_mul_left hc

theorem large_step (hb : 1 < b) (hk : 3 ≤ k) (hc : c ≤ a t^(k-3))
    (hu : u^(k-2) < c*a t) (ha : a t+a b ≤ (u+1)*(a t-a (t-1))) :
    1 < a t-a (t-1) := by
  have hi := above hb
  by_contra! hh
  have hd := Nat.mul_le_mul_left (u+1) hh
  rw [Nat.mul_one] at hd
  have hl := Nat.pow_le_pow_left (show a t ≤ u by omega) (k-2)
  have ht := (hl.trans_lt hu).trans_le (Nat.mul_le_mul_right _ hc)
  rw [←Nat.pow_succ,show (k-3).succ=k-2 by omega] at ht
  exact lt_irrefl _ ht

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.Passage.crosses
#print axioms A211384Rounding.LastFall.large_step
