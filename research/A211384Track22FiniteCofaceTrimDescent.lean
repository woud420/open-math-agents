import A211384Track22FiniteCofaceTrimBinary
import A211384Track22FiniteCofacePairHigh

/-!
# Testing both sides independently and the base with no interval assumption
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TrimSmall (p z : Nat) := TrimLimit p z ∨ TrimBinary p z ∨ TrimBoth p z

theorem TrimSmall.short (ht : TrimSmall p z) (h : Prior n) (hp : IsPrime p)
    (hn : p*z≤n) (he : a (p*z)=modulus (p*z)) : ¬TallJump p z := by
  rcases ht with ht|ht|ht <;> exact ht.short h hp hn he

theorem Peak.trim_small_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : TrimSmall p z) (hq : TrimSmall q z) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨_,h₁,h₂⟩ := h.step_resets (by omega) (by omega) hs hf
  have hp' := Nat.zero_lt_of_lt h.pair.left.large
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  exact (h.tall_either hz hs hf hh).elim
    (hp.short h.before h.pair.left (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hq')) h₁)
    (hq.short h.before h.pair.right (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hp')) h₂)

theorem Peak.pair_power_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hr : IsPrime r) (ht : IsPrime s) (hx : 1<x)
    (he : z=r*(s*x)) (hk : 3^(k+1)<r*s)
    (hb : pairBudget r s x^(k+1)≤a (z-1)^k*G r s x^(k+1)*a x) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  have hv := h.modulus_square_high hz hs hf hh
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large)
    (Nat.zero_lt_of_lt h.pair.right.large))
  subst z
  exact Nat.not_le_of_lt (h.before.pair_power_square hr ht.large hx hn hv hk)
    (Nat.le_trans (Nat.pow_le_pow_left (pair_budget_le hr ht (by omega)) _) hb)

end A211384Rounding
#print axioms A211384Rounding.TrimSmall.short
#print axioms A211384Rounding.Peak.trim_small_descent
#print axioms A211384Rounding.Peak.pair_power_descent
