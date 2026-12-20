import A211384Track22FiniteCornerSlots
import A211384Track22FiniteCornerSum

/-!
# Remove a common factor once per level before multiplying the remainders
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def cornerCut (p q z b : Nat) (u : Nat × Nat) :=
  residual (cornerNew p q z u.1 u.2) b

theorem corner_cut_paid (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z) (b : Nat)
    (hi : CornerIndex z i) (hj : CornerIndex z j) (hl : i+j≤d) :
    cornerRaw p q z i j∣b^(i.log2+j.log2+1)*cornerSum z (cornerCut p q z b) d := by
  induction d generalizing i j with
  | zero => have := hi.1;omega
  | succ d ih =>
    let f := cornerCut p q z b
    by_cases he : i+j≤d
    · apply Nat.dvd_trans (ih hi hj he)
      apply Nat.mul_dvd_mul_left
      apply Finset.prod_dvd_prod_of_subset
      intro w hw
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hw).1,Nat.le_succ_of_le (Finset.mem_filter.mp hw).2⟩
    have hl' : cornerBefore p q z i j∣b^(i.log2+j.log2)*cornerSum z f d := by
      apply (corner_before_spec hz).mpr
      intro v w hv
      have h₁ := hv.2.2.2.2
      exact Nat.dvd_trans (ih hv.1 hv.2.1 (by omega))
        (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow _ (hv.depth hi hj)) _)
    have hn : cornerNew p q z i j∣f (i,j)*b := by
      have hm := Nat.mul_pos (positive (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hi.1))
        (positive (Nat.mul_pos (Nat.zero_lt_of_lt hq.large) hj.1))
      exact (residual_spec (Nat.pos_of_dvd_of_pos (residual_dvd ..) hm)).mp (Nat.dvd_refl _)
    rw [corner_identity hp hq hz hi hj,Nat.pow_succ']
    apply Nat.dvd_trans (Nat.mul_dvd_mul hn hl')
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

theorem corner_cut_cap (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z))
    (b : Nat) :
    requirement p q z∣b^(2*z.log2-1)*∏ u∈cornerPairs z,cornerCut p q z b u := by
  rw [corner_exact hp hq hz ha hb]
  apply Finset.lcm_dvd
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := (corner_pairs_iff hz).mp hij
  have h₁ := tie_log_drop hi.1 hi.2.1 hi.2.2
  have h₂ := tie_log_drop hj.1 hj.2.1 hj.2.2
  change cornerRaw p q z i j∣_
  apply Nat.dvd_trans (corner_cut_paid hp hq hz b hi hj (Nat.le_refl _))
  exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega))
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))

end A211384Rounding
#print axioms A211384Rounding.corner_cut_paid
#print axioms A211384Rounding.corner_cut_cap
