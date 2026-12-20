import A211384Track22FiniteReturnSupportCost
import A211384Track22OriginEqualExact
import A211384Track22OriginRungTop

/-!
# Descent from the prime factors of the least-prime quotient after cancellation
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_residual_descent (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (he : z=r*x) (ht : TieLeast r z)
    (hb : 0<b)
    (hi : (b≤3 ∧ (residual (Q r x) b).primeFactors.card≤2) ∨
      (b≤a r ∧ (residual (Q r x) b).primeFactors.card≤3 ∧ (3≤r ∨ ¬210∣z)) ∨
      ((3*multiplier (p*q*z)*b≤a (Nat.sqrt z) ∨ p=q ∧ 36*b≤a (Nat.sqrt z)) ∧
        (residual (Q r x) b).primeFactors.card≤5) ∨
      (p=q ∧ 108*multiplier (p*q*z)*b≤a (Nat.sqrt z) ∧
        (residual (Q r x) b).primeFactors.card≤7)) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  have hx := Nat.pos_of_mul_pos_left (show 0<r*x by omega)
  obtain ⟨_,hd,hl,_⟩ := return_leftover (Nat.zero_lt_of_lt ht.1.large) hx hb
  have hu {k c : Nat} := h.return_least hz hs hf hh he ht hb hl hd (k:=k) (c:=c)
  rcases hi with ⟨hv,ha⟩|⟨hv,ha,hj⟩|⟨hm,ha⟩|⟨rfl,hm,ha⟩
  · have := h.return_two_support hz hs hf hh he ht hb hv
    omega
  · obtain ⟨w,_,_,_,hu,_⟩ := h.return_three_support hz hs hf hh he ht hb hv ha
    exact (hj.resolve_left (by omega)) ⟨w,hu⟩
  · apply Nat.not_lt_of_ge ha
    rcases hm with hm|⟨rfl,hm⟩
    · exact hu (k:=1) (h.rung_grow hz hs hf hh) hm (by decide)
    have h₁ := h.equal_cube hz hs hf hh
    rw [←(h.step_resets (by omega) (by omega) hs hf).1] at h₁
    exact hu (k:=1) h₁ hm (by decide)
  exact Nat.not_lt_of_ge ha (hu (k:=2) (h.equal_fourth hz hs hf hh) hm (by decide))

end A211384Rounding
#print axioms A211384Rounding.Peak.return_residual_descent
