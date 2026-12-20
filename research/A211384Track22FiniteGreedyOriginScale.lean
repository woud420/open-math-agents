import A211384Track22FiniteGreedyOriginWidth

/-!
# Only a bounded prime deletion can supply the factor in a narrow family
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_threshold (_hy : 1≤y) (hc : 0<c) (hh : (2*c)^8≤y) :
    ∃ m, 0<m ∧ (2*(c*m))^4≤y ∧ y<(m+1)^8 := by
  obtain ⟨w,hw,hw'⟩ := least_of_exists (P:=fun i=>y<(2*c*i)^4)
    ⟨y+1,lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (Nat.le_mul_of_pos_left _
      (Nat.mul_pos (by decide) hc)) (Nat.le_self_pow (by decide) _))⟩
  have h₁ : 1<w := by
    by_contra! h₁
    exact Nat.not_lt_of_ge (le_trans (Nat.pow_le_pow_left (show 2*c*w≤2*c by simpa using Nat.mul_le_mul_left (2*c) h₁) _)
      (le_trans (Nat.pow_le_pow_right (by omega) (by decide : 4≤8)) hh)) hw
  refine ⟨w-1,by omega,?_,?_⟩
  · rw [←Nat.mul_assoc]
    exact Nat.le_of_not_lt (hw' _ (by omega))
  rw [Nat.sub_add_cancel h₁.le]
  have he := Nat.pow_lt_pow_left hw (by decide : 2≠0)
  rw [←Nat.pow_mul,Nat.mul_pow,Nat.pow_two y] at he
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le he (Nat.mul_le_mul_right _ hh))

theorem OriginExclusive.prime_bound {l : Finset Nat} (h : OriginExclusive p q z d b i t u l)
    (hh : Peak p q z) (hc : ¬Nat.Prime z) (hi : PrimeCut z i)
    (ht : a (z-1)<originTerm p z d i^k) :
    z/i≠p ∧ z/i<(2*p+1)^k := by
  have hp := Nat.zero_lt_of_lt hh.pair.left.large
  have hq := Nat.zero_lt_of_lt hh.pair.right.large
  obtain ⟨v,w,hu,_⟩ := h
  have hd := hu.2.2.2.2.1
  have hv := hu.2.2.2.2.2.2.1
  constructor
  · intro he
    apply hv.2.1
    apply divides
    rw [←he]
    exact Nat.dvd_trans (Nat.mul_dvd_mul_left _ hd) (by rw [Nat.div_mul_cancel hi.1.2.2])
  by_contra! he
  have h₁ := Nat.mul_le_mul_right i he
  rw [Nat.div_mul_cancel hi.1.2.2] at h₁
  have hm := hh.before.span_repeat_strict hh.pair.left
    (rise_cut_large hh.base (fun hh=>hc (prime_iff.mp hh)) hi) h₁
    (Nat.le_mul_of_pos_left z (Nat.mul_pos hp hq))
  exact Nat.not_lt_of_ge (le_trans (Nat.pow_le_pow_left
    (Nat.le_of_dvd (q_pos hp hi.1.1) (origin_term_quot hp hi.1)) _) hm) ht

end A211384Rounding
#print axioms A211384Rounding.origin_threshold
#print axioms A211384Rounding.OriginExclusive.prime_bound
