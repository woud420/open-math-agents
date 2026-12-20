import A211384Track22FiniteSpanGridHidden

/-!
# Small sources must be covered by a large fraction of the prime powers
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {i B : Nat}

theorem span_visible_bound (hi : i∣x) (hx : 0<x) (hb : 1<B) :
    x≤2^(2*(∑ r ∈ spanVisible x B i, tieWeight x r))*(B^(spanShort x B).card*i) := by
  have h₂ : (∏ r ∈ spanVisible x B i, r^x.factorization r)*
      (∏ r ∈ spanHidden x B i, r^x.factorization r)=x :=
    Eq.trans (Finset.prod_filter_mul_prod_filter_not _ _ _) (Nat.prod_primeFactors_pow_factorization hx.ne').symm
  apply Nat.le_trans (Nat.le_of_eq h₂.symm)
  apply Nat.mul_le_mul _ (span_hidden_bound hi hx hb)
  rw [Finset.mul_sum,←Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod'
  intro r hr
  have hh := Nat.lt_log2_self (n:=r^x.factorization r)
  have ht := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hr).1
  have hl := Nat.le_self_pow (ht.1.factorization_pos_of_dvd ht.2.2 ht.2.1).ne' r
  have hw := ht.1.two_le
  have hv : 0<tieWeight x r := by
    unfold tieWeight
    by_contra! hv
    rw [show (r^x.factorization r).log2=0 by omega] at hh
    omega
  exact Nat.le_trans hh.le (Nat.pow_le_pow_right (by decide)
    (by unfold tieWeight at *;omega))

theorem span_visible_weight (hi : i∣x) (hx : 0<x) (hb : 1<B)
    (hl : (B^(spanShort x B).card*i)^(k+1)<x^k) :
    tieTotal x<2*(k+1)*(∑ r ∈ spanVisible x B i, tieWeight x r) := by
  have h₁ := Nat.pow_le_pow_left (span_visible_bound hi hx hb) (k+1)
  rw [Nat.mul_pow,←Nat.pow_mul,Nat.pow_succ x] at h₁
  have h₂ := Nat.lt_of_le_of_lt h₁ (Nat.mul_lt_mul_of_pos_left hl (Nat.two_pow_pos _))
  rw [Nat.mul_comm _ (x^k)] at h₂
  have h₃ := Nat.lt_of_mul_lt_mul_left h₂
  have h₄ := Nat.lt_of_le_of_lt (tie_total_lower hx) h₃
  rw [Nat.mul_right_comm 2 _ (k+1)] at h₄
  exact Nat.lt_of_not_ge (fun he=>Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) he) h₄)

theorem span_visible_dvd (hi : i∣x) (hx : 0<x) (hr : r∈spanVisible x B i) :
    spanSlice B r∣x ∧ i∣x/spanSlice B r := by
  obtain ⟨hr,hv⟩ := Finset.mem_filter.mp hr
  have hh := Nat.dvd_trans hv (Nat.div_dvd_of_dvd hi)
  refine ⟨hh,?_⟩
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_dvd_of_pos hh hx)
  rw [Nat.mul_div_cancel' hh]
  exact Nat.dvd_trans (Nat.mul_dvd_mul_right hv _) (by rw [Nat.div_mul_cancel hi])

end A211384Rounding
#print axioms A211384Rounding.span_visible_bound
#print axioms A211384Rounding.span_visible_weight
#print axioms A211384Rounding.span_visible_dvd
