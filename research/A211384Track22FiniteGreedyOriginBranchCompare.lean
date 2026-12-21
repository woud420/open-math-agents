import A211384Track22FiniteGreedyOriginBranchLeaf

/-!
# An arbitrary multiplier reduction preserves a weighted four-leaf obstruction
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat} {D : Nat→Nat}

def originBranchFee (b p q z : Nat) :=
  originBranchSpan b p z * originBranchSpan b q z *
    (originBranchSpan b (p*q) z * originBranchSpan b 1 z)

theorem OriginStrip.old (h : OriginStrip D b) (hu : 0<b) (hp : IsPrime p) (hz : 1<z)
    (ha : a z=A211384Rounding.modulus z) (hb : a (p*z)=A211384Rounding.modulus (p*z)) :
    a (p*z)≤(primeRows z).lcm (originBranchLeaf D p)*originBranchSpan b p z := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hz' := Nat.zero_lt_of_lt hz
  rw [origin_term_recover hp hz ha hb]
  exact Nat.le_of_dvd (Nat.mul_pos (h.leaves_pos hp'
    (fun _ hi=>((prime_rows_iff hz').mp hi).1.1)) (Nat.pow_pos hu))
    (h.retain hp' hz' (Finset.Subset.refl _)).2

theorem OriginStrip.compare (h : OriginStrip D b) (hu : 0<b)
    (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (ha : a z=A211384Rounding.modulus z) (hb : a (p*z)=A211384Rounding.modulus (p*z)) (hc : a (q*z)=A211384Rounding.modulus (q*z)) :
    slots p q z * ((primeRows z).lcm (originBranchLeaf D (p*q))*
      (primeRows z).lcm (originBranchLeaf D 1)) <
    ((primeRows z).lcm (originBranchLeaf D p)*(primeRows z).lcm (originBranchLeaf D q))*
        (originBranchSpan b p z*originBranchSpan b q z) := by
  have hz' := Nat.zero_lt_of_lt hz
  have hq' := Nat.zero_lt_of_lt hq.large
  have hh : (primeRows z).lcm (originLeaf 1)∣a z := by
    apply Finset.lcm_dvd
    intro j hj
    rw [originLeaf,Nat.one_mul]
    exact divides ((prime_rows_iff hz').mp hj).1.2.2
  have hv := Nat.mul_lt_mul_of_pos_right (coface_price hq.large hp.large hz').1
    (Nat.mul_pos (positive hz') (positive (Nat.mul_pos hq' hz')))
  rw [slots_swap,←Nat.mul_assoc (Q p z),quot] at hv
  have ht := Nat.le_of_dvd (Nat.mul_pos (pitch_pos hp.large (Nat.mul_pos hq' hz'))
    (positive (Nat.mul_pos hq' hz'))) (Nat.dvd_trans
      (h.retain (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hq') hz' (Finset.Subset.refl _)).1
      (origin_crown_bound hp hq hz ha hb hc))
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul ht (Nat.le_of_dvd
    (positive hz') (Nat.dvd_trans (h.retain (by decide) hz' (Finset.Subset.refl _)).1 hh))))
  apply lt_of_lt_of_le _ (by
    convert Nat.mul_le_mul (h.old hu hp hz ha hb) (h.old hu hq hz ha hc) using 1 <;> ac_rfl)
  convert hv using 1 <;> ac_rfl

end A211384Rounding
#print axioms A211384Rounding.OriginStrip.compare
#print axioms A211384Rounding.OriginStrip.old
