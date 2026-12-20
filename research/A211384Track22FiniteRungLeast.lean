import A211384Track22FiniteRungThinJump

/-!
# A cluster forced by any separated prefix at the least prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem rung_exp_range (hp : 1<r) (hk : 1<k) :
    r≤r^(k-1) ∧ rungStretch r k≤r*r^k ∧
      (r≠2 → rungStretch r k≤r*r^(k-1)) := by
  have hv := Nat.pow_le_pow_right (by omega : 0<r) (by omega : 1≤k-1)
  rw [Nat.pow_one] at hv
  refine ⟨hv,?_,?_⟩
  · unfold rungStretch
    split
    · subst r
      rw [Nat.pow_succ']
      omega
    exact Nat.le_mul_of_pos_left _ (by omega)
  intro hr
  rw [rungStretch,if_neg hr,←Nat.pow_succ',show (k-1).succ=k by omega]

theorem Peak.rung_least_thin (h : Peak p q (r*x)) (hz : 27≤r*x)
    (hs : (test p q (r*x)).oneSided (a (r*x-1)+2)) (hf : (test p q (r*x)).fits (a (r*x-1)+2))
    (hh : a (r*x-1)<2*(slots p q (r*x)+1))
    (hr : TieLeast r (r*x)) (hx : 1<x) (hk : 1<k)
    (hm : (3*multiplier (p*q*(r*x)))^2≤a (Nat.sqrt x))
    (hd : 0<d) (ht : rungStretch r k≤r*r^d)
    (hw : ScaleWidth r (rungFront r x d) 1) :
    RungPanel x (r^d) (rungStretch r k) k := by
  have hp := hr.1.large
  have hn := Nat.le_mul_of_pos_left (r*x) (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large)
    (Nat.zero_lt_of_lt h.pair.right.large))
  have hv := h.high_slot (by omega) hs hf hh
  have ha := (h.step_resets (by omega) (by omega) hs hf).1
  have hl := Nat.le_self_pow (by omega : d≠0) r
  have hc := Nat.pow_le_pow_left hm (k-1)
  rw [←Nat.pow_mul] at hc
  apply h.before.rung_band_thin hr.1 hx hn hv.2.1 (by omega) hl ht ha
    (rung_front_paid r x d) (rung_paid_pos (by omega)) (h.rung_grow hz hs hf hh) _
    (rung_thin_cost hp hx hr.rung_front hw)
  have hm' := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt (h.rung_grow hz hs hf hh))
  exact Nat.le_trans (Nat.pow_le_pow_right hm' (by omega)) hc

end A211384Rounding
#print axioms A211384Rounding.rung_exp_range
#print axioms A211384Rounding.Peak.rung_least_thin
