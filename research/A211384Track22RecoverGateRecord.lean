import A211384Track22RecoverGateCompare
import A211384Track22FiniteSquareDilationRecord
import A211384Track22PrimeOrigin

/-!
# Arbitrarily large doublings with no hypothesis on earlier products
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem record_horizon (h : 16 ≤ k) : 48*k*k < 2^k := by
  induction k,h using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.pow_succ]
    have := Nat.mul_le_mul_right k hk
    nlinarith

theorem arbitrary_double (b : ℕ) : ∃ x, 1 < x ∧ b < Q 2 x := by
  let k := b+16
  have hk : 16 ≤ k := by unfold k;omega
  have hh := record_horizon hk
  have hd : 24*k ≤ 48*k*k := by
    have := Nat.le_mul_of_pos_right (48*k) (by omega : 0 < k)
    omega
  obtain ⟨x,hx,_,hv⟩ := dilation_record (by omega : 10 ≤ k) hh hd
  refine ⟨x,hx,?_⟩
  by_contra! hc
  have ht := hc.trans (Nat.lt_two_pow_self (n:=b)).le
  have hu := Nat.pow_le_pow_left ht (20*k+1)
  rw [←Nat.pow_mul] at hu
  have hy : b*(20*k+1) ≤ 48*k*k-24*k := by
    have : b+16=k := rfl
    apply Nat.le_sub_of_add_le
    nlinarith
  exact hv.not_ge (hu.trans (Nat.pow_le_pow_right (by decide) hy))

theorem late_double (b d : ℕ) : ∃ x, d < x ∧ b < Q 2 x := by
  obtain ⟨x,hx,hv⟩ := arbitrary_double (b+a (2*d))
  refine ⟨x,?_,by omega⟩
  by_contra! hl
  have hh := Nat.le_mul_of_pos_right (Q 2 x) (positive (by omega : 0 < x))
  rw [quot] at hh
  have := hh.trans (term_mono (Nat.mul_le_mul_left 2 hl))
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.record_horizon
#print axioms A211384Rounding.LastFall.arbitrary_double
#print axioms A211384Rounding.LastFall.late_double
