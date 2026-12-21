import A211384Track22FiniteReturnBillGaps

/-!
# The two competing inequalities force an additive gap on the same side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem ReturnTerms.double (h : ReturnTerms p q z) (hc : Crossing p q z)
    (hh : k*a z≤Q p (z-1)*a (z-1)) (hk : 0<k) :
    Q p z+2*k<Q p (z-1) ∧ 2*Q p (q*z)+2*k<Q p (z-1) := by
  have hi := (h.paid_gaps hc hh hk).2
  have hu := (h.rate hc hh hk).1
  have hv : 2*Q p (q*z)<Q p (z-1) := by omega
  refine ⟨?_,by omega⟩
  by_contra! hn
  have ht := Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_right _ (show Q p (z-1)-Q p z≤2*k by omega))
  rw [Nat.mul_comm 2 k,Nat.mul_assoc] at ht
  exact Nat.lt_asymm hv (Nat.lt_of_mul_lt_mul_left ht)

theorem ReturnTerms.indices (h : ReturnTerms p q z) (hc : Crossing p q z)
    (hk : 0<k) (hi : k*z≤p*(z-1)) :
    Q p z+2*Q k z<Q p (z-1) ∧ 2*Q p (q*z)+2*Q k z<Q p (z-1) :=
  h.double hc (by rw [quot,quot];exact term_mono hi) (q_pos hk (by have := hc.hz;omega))

theorem ReturnTerms.odd (h : ReturnTerms p q z) (hc : Crossing p q z) (hp : 3≤p) :
    Q p z+2*Q 2 z<Q p (z-1) ∧ 2*Q p (q*z)+2*Q 2 z<Q p (z-1) := by
  have := hc.hz
  exact h.indices hc (by decide) (Nat.le_trans (by omega : 2*z≤3*(z-1))
    (Nat.mul_le_mul_right _ hp))

theorem ReturnTerms.two (h : ReturnTerms 2 q z) (hc : Crossing 2 q z) :
    Q 2 z+2<Q 2 (z-1) ∧ 2*Q 2 (q*z)+2<Q 2 (z-1) := by
  have := hc.hz
  exact h.double hc (by rw [Nat.one_mul,quot];exact term_mono (by omega)) (by decide)

end A211384Rounding
#print axioms A211384Rounding.ReturnTerms.double
#print axioms A211384Rounding.ReturnTerms.indices
#print axioms A211384Rounding.ReturnTerms.odd
#print axioms A211384Rounding.ReturnTerms.two
