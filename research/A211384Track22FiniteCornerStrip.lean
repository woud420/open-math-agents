import A211384Track22OriginCornerStrip
import A211384Track22FiniteCornerRectangle

/-!
# A single global cancellation before discounting small powers at each level
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def cornerAfter (p q z m i j : Nat) :=
  residual (cornerRaw p q z i j) m

def cornerKept (p q z m i j : Nat) :=
  Nat.gcd (cornerAfter p q z m i j) (cornerNew p q z i j)

def cornerDiscount (p q z m b : Nat) (u : Nat × Nat) :=
  residual (cornerKept p q z m u.1 u.2) b

theorem corner_clean_paid (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z) (m b : Nat)
    (hi : CornerIndex z i) (hj : CornerIndex z j) (hl : i+j≤d) :
    cornerAfter p q z m i j∣b^(i.log2+j.log2+1)*cornerSum z (cornerDiscount p q z m b) d := by
  induction d generalizing i j with
  | zero => have := hi.1;omega
  | succ d ih =>
    let f := cornerDiscount p q z m b
    by_cases he : i+j≤d
    · apply Nat.dvd_trans (ih hi hj he)
      apply Nat.mul_dvd_mul_left
      apply Finset.prod_dvd_prod_of_subset
      intro w hw
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hw).1,Nat.le_succ_of_le (Finset.mem_filter.mp hw).2⟩
    have hl' : cornerBefore p q z i j∣b^(i.log2+j.log2)*cornerSum z f d*m := by
      apply (corner_before_spec hz).mpr
      intro v w hv
      have h₁ := hv.2.2.2.2
      have hp' := Nat.zero_lt_of_lt hp.large
      have hq' := Nat.zero_lt_of_lt hq.large
      rw [←residual_spec (Nat.pos_of_dvd_of_pos (corner_raw_need hp' hq' hz hv.1 hv.2.1)
        (requirement_pos hp' hq' hz))]
      exact Nat.dvd_trans (ih hv.1 hv.2.1 (by omega))
        (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow _ (hv.depth hi hj)) _)
    have hp' := Nat.zero_lt_of_lt hp.large
    have hq' := Nat.zero_lt_of_lt hq.large
    have hu := Nat.pos_of_dvd_of_pos (corner_raw_need hp' hq' hz hi hj)
      (requirement_pos hp' hq' hz)
    have hn : cornerKept p q z m i j∣f (i,j)*b := by
      have hg := Nat.gcd_pos_of_pos_left (cornerNew p q z i j)
        (Nat.pos_of_dvd_of_pos (residual_dvd _ m) hu)
      exact (residual_spec hg).mp (Nat.dvd_refl _)
    rw [cornerKept,cornerAfter,corner_identity hp hq hz hi hj] at hn
    rw [cornerAfter,corner_identity hp hq hz hi hj,Nat.pow_succ']
    rw [corner_identity hp hq hz hi hj] at hu
    have h₀ := Nat.pos_of_mul_pos_right hu
    have h₁ := Nat.pos_of_mul_pos_left hu
    apply Nat.dvd_trans ((residual_spec hu).mpr (corner_strip_discount h₀ h₁ hl' hn))
    rw [Nat.mul_comm (f (i,j)),Nat.mul_mul_mul_comm]
    apply Nat.mul_dvd_mul_left
    let l := (cornerPairs z).filter (fun u=>u.1+u.2≤d)
    have h₂ : (i,j)∉l := fun hv=>he (Finset.mem_filter.mp hv).2
    change f (i,j)*(∏ u∈l,f u) ∣ _
    rw [←Finset.prod_insert h₂]
    apply Finset.prod_dvd_prod_of_subset
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact Finset.mem_filter.mpr ⟨(corner_pairs_iff hz).mpr ⟨hi,hj⟩,hl⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,
      Nat.le_succ_of_le (Finset.mem_filter.mp hw).2⟩

theorem corner_clean_cap (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z))
    (m b : Nat) :
    residual (requirement p q z) m∣b^(2*z.log2-1)*∏ u∈cornerPairs z,cornerDiscount p q z m b u := by
  rw [residual_spec (requirement_pos (Nat.zero_lt_of_lt hp.large)
    (Nat.zero_lt_of_lt hq.large) hz),corner_exact hp hq hz ha hb]
  apply Finset.lcm_dvd
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := (corner_pairs_iff hz).mp hij
  have h₁ := tie_log_drop hi.1 hi.2.1 hi.2.2
  have h₂ := tie_log_drop hj.1 hj.2.1 hj.2.2
  change cornerRaw p q z i j∣_
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  rw [←residual_spec (Nat.pos_of_dvd_of_pos (corner_raw_need hp' hq' hz hi hj)
    (requirement_pos hp' hq' hz))]
  apply Nat.dvd_trans (corner_clean_paid hp hq hz m b hi hj (Nat.le_refl _))
  exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega))
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))

end A211384Rounding
#print axioms A211384Rounding.corner_clean_paid
#print axioms A211384Rounding.corner_clean_cap
