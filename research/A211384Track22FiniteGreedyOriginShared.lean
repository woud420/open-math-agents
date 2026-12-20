import A211384Track22FiniteGreedyOriginAlloc

/-!
# At one fixed power, absence from earlier increases forces disjoint complements
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_first_cost (h : Peak p q z) (hx : 1<x)
    (hl : x<z) (hd : x∣z) (hc : 1<c) (he : ¬OriginRise p q z c) :
    ¬c∣lossDiv p q x ∧ ¬c∣lossDiv q p x := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hh : ¬c∣lossDiv p q x := fun hv=>he (h.origin_earlier_payment h.pair hx
    (Nat.mul_lt_mul_of_pos_left hl (Nat.mul_pos hp hq)) (Nat.mul_dvd_mul_left _ hd) hc hv)
  exact ⟨hh,fun hv=>hh (loss_flip hq hp (by omega) hv)⟩

theorem Peak.origin_second_cost (h : Peak p q z) (hr : IsPrime r) (hs : 1<s) (hw : 0<w)
    (hz : z=r*(s*w)) (hn : r≠p) (hc : 1<c) (he : ¬OriginRise p q z c) :
    ¬c∣lossDiv r p (q*w) := by
  have hp := h.pair.left
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq := h.pair.right.large
  have hr' := Nat.zero_lt_of_lt hr.large
  have hx := lt_of_le_of_lt hw (lt_index hq hw)
  have hv : p*q*z=s*(r*p*(q*w)) := by rw [hz];ac_rfl
  have hl : r*p*(q*w)<p*q*z := by
    rw [hv]
    exact lt_index hs (Nat.mul_pos (Nat.mul_pos hr' hp') (Nat.zero_lt_of_lt hx))
  exact fun hh=>he (h.origin_earlier_payment ⟨hr,hp,or_iff_not_imp_left.mpr
    (fun he=>fun hh=>hn (by omega))⟩ hx hl (by rw [hv];exact Nat.dvd_mul_left ..) hc hh)

theorem Peak.origin_disjoint (h : Peak p q z) (hz : 0<z) (hs : SmallFour z)
    (hi : CornerIndex z i) (hj : CornerIndex z j) (hc : 1<c)
    (ht : c∣cornerRaw p q z i j) (he : ¬OriginRise p q z c) : Nat.lcm i j=z := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hd := Nat.lcm_dvd hi.2.2 hj.2.2
  have hn := Nat.le_of_dvd hz hd
  by_contra! hu
  obtain ⟨r,x,hr,hrx,hx⟩ := prime_deletion (by omega : Nat.lcm i j<z) hd
  have hx' := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  have hv := (small_four_not_prime hr hx' (hrx ▸ hs)).1
  have hl : x<z := by rw [hrx];exact lt_index hr.large hx'
  have hw : x∣z := by rw [hrx];exact Nat.dvd_mul_left ..
  exact (h.origin_first_cost hv hl hw hc he).1 (Nat.dvd_trans ht
    (corner_earlier hp hq hi.1 hj.1 hx' hl hw (Nat.dvd_trans (Nat.dvd_lcm_left ..) hx)
      (Nat.dvd_trans (Nat.dvd_lcm_right ..) hx)))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_first_cost
#print axioms A211384Rounding.Peak.origin_second_cost
#print axioms A211384Rounding.Peak.origin_disjoint
