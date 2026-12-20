import A211384Track22FiniteGreedyOriginRetainOuter

/-!
# The debit to credit ratio within one local grid uses the earlier comparison at its root
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_local_lower (h : Peak p p z) (hi : CornerIndex z i)
    (k : Nat) :
    ∏ j∈originLocal p i k,faceDebit p p z j ≤ Q p i := by
  have hp := h.pair.left.large
  have hp' := Nat.zero_lt_of_lt hp
  have hz := Nat.zero_lt_of_lt h.base
  have hv : originRows p i⊆facePrefix z z := by
    intro j hj
    have hu := ((origin_rows_iff hi.1).mp hj).1
    have hw := lt_of_le_of_lt (Nat.le_of_dvd hi.1 hu) hi.2.1
    exact (face_mem hz).mpr ⟨⟨origin_rows_pos hj,hw,Nat.dvd_trans hu hi.2.2⟩,hw⟩
  have hx : ∀ j∈originRows p i,a (p*j)∣Q p i*a z := by
    intro j hj
    have hu := ((origin_rows_iff hi.1).mp hj).1
    apply Nat.dvd_trans (divides (Nat.mul_dvd_mul_left p hu))
    rw [←quot]
    exact Nat.mul_dvd_mul_left _ (divides hi.2.2)
  have hu := (origin_face_prefix hp' hz (Nat.mul_pos (q_pos hp' hi.1) (positive hz))
    (Nat.dvd_mul_left ..) hx z p).2
  rw [Finset.inter_eq_right.mpr hv] at hu
  have hw := Nat.dvd_of_mul_dvd_mul_right (positive hz) hu

  have hm : 0<∏ j∈originRows p i,faceDebit p p z j :=
    Finset.prod_pos fun _ hj=>face_debit_pos hp' (origin_rows_pos hj)
  exact le_trans (Nat.le_of_dvd hm (Finset.prod_dvd_prod_of_subset _ _ _
    (origin_local_sub hp hi.1 k))) (Nat.le_of_dvd (q_pos hp' hi.1) hw)

def originLocalCount (k s : Nat) := (k.log2+1)^s+1
def originLocalFee (p z b k s : Nat) :=
  (b^((p*p*z).log2+1))^originLocalCount k s

theorem origin_local_count (hz : 0<z) (hi : CornerIndex z i)
    (ho : z.primeFactors.card≤s) (p k : Nat) :
    (originLocal p i k).card≤originLocalCount k s := by
  have hv := Nat.le_trans (Finset.card_le_card (Nat.primeFactors_mono hi.2.2 hz.ne')) ho
  exact le_trans (Finset.card_insert_le ..) (Nat.add_le_add_right
    (le_trans (Finset.card_le_card Finset.inter_subset_right) (origin_layer_count hi.1 hv _)) _)

theorem Peak.origin_local_ratio (h : Peak p p z) (hn : ¬Nat.Prime z)
    (ho : z.primeFactors.card≤s) (hi : i∈originCaps p z) (hb : 0<b)
    (hm : ∀ j∈originLocal p i k,OriginMinor (p*p*z) (p*p*j) b) :
    OriginRatio (faceDebit p p z) (faceCredit p p z) (originLocal p i k)
      (originSidePurse p i k*originLocalFee p z b k s) := by
  have hp := h.pair.left.large
  have hp' := Nat.zero_lt_of_lt hp
  have hz := Nat.zero_lt_of_lt h.base
  have hi' := ((origin_caps_iff hz).mp hi).1
  have hl := rise_cut_large h.base (fun he=>hn (prime_iff.mp he)) hi'
  have hh := h.before _ _ _ h.pair hl
    (Nat.mul_lt_mul_of_pos_left hi'.1.2.1 (Nat.mul_pos hp' hp'))
  have he : 0<originUpperProduct p (originLocal p i k) :=
    Finset.prod_pos fun j hj=>mul_pos_of_step (Nat.mul_pos (Nat.mul_pos hp' hp')
      (origin_sheet_row h.pair.left hz hi hj).1.1)
  have hv := Nat.le_of_dvd (Nat.mul_pos he (origin_side_purse_pos hp' hi'.1.1 k))
    (origin_local_upper h.pair.left hi'.1.1 k)
  have hu : ∀ j∈originLocal p i k,
      multiplier (p*p*j)≤faceCredit p p z j*b^((p*p*z).log2+1) := by
    intro j hj
    obtain ⟨hj',h₀⟩ := origin_sheet_row h.pair.left hz hi hj
    exact Nat.le_of_dvd (Nat.mul_pos (face_credit_pos hp' hp' hj'.1) (Nat.pow_pos hb))
      (origin_credit_on_row hp' hp hz hj' hb (hm j hj) h₀)
  have ht := Finset.prod_le_prod' hu
  rw [Finset.prod_mul_distrib,Finset.prod_const] at ht
  have hk := Nat.pow_le_pow_right (Nat.pow_pos hb (n:=(p*p*z).log2+1))
    (origin_local_count hz hi'.1 ho p k)
  apply le_trans (h.origin_local_lower hi'.1 k) (le_trans hh (le_trans hv _))
  rw [Nat.mul_comm (originUpperProduct ..),Nat.mul_assoc,Nat.mul_comm (originLocalFee ..)]
  exact Nat.mul_le_mul_left _ (le_trans ht (Nat.mul_le_mul_left _ hk))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_local_ratio
