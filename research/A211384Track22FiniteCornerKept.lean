import A211384Track22FiniteCornerStrip

/-!
# Quantitative size of a single surviving shared factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem corner_clean_surplus (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) (hd : 0<b) (hm : 0<m)
    (hr : z≤r*z.totient) (ht : b^(2*z.log2-1)*(c*m)<requirement p q z) :
    ∃ i j, CornerIndex z i ∧ CornerIndex z j ∧
      c<cornerDiscount p q z m b (i,j)^cornerCost r z i j := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' := Nat.zero_lt_of_lt hz
  apply corner_cost_surplus hz _ hr
  have he : 0<∏ u∈cornerPairs z,cornerDiscount p q z m b u := by
    apply Finset.prod_pos
    rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := (corner_pairs_iff hz').mp hij
    have hv := corner_raw_need hp' hq' hz' hi hj
    exact Nat.pos_of_dvd_of_pos (residual_dvd ..)
      (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos (residual_dvd _ m)
        (Nat.pos_of_dvd_of_pos hv (requirement_pos hp' hq' hz'))))
  have hl := (residual_spec (requirement_pos hp' hq' hz')).mp
    (corner_clean_cap hp hq hz' ha hb m b)
  have hg := Nat.lt_of_lt_of_le ht (Nat.le_of_dvd
    (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hd) he) hm) hl)
  rw [←Nat.mul_assoc] at hg
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right hg)

theorem corner_kept_survives (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j)
    (hd : t∣cornerKept p q z m i j) :
    t∣residual (requirement p q z) m ∧ t∣cornerNew p q z i j := by
  have hv := corner_raw_need hp hq hz hi hj
  have hu := requirement_pos hp hq hz
  exact ⟨Nat.dvd_trans (Nat.dvd_trans hd (Nat.gcd_dvd_left ..))
    (corner_strip_pair hu (Nat.pos_of_dvd_of_pos hv hu) hv),
    Nat.dvd_trans hd (Nat.gcd_dvd_right ..)⟩

end A211384Rounding
#print axioms A211384Rounding.corner_clean_surplus
#print axioms A211384Rounding.corner_kept_survives
