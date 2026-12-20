import A211384Track22FiniteCofaceSlowRequired

/-!
# Descent by a lower bound on the common parts at small prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.slow_gcd_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : 60≤p) (hl : p≤q) (ht : 16≤z.log2.log2) (he : 8*k≤z.log2.log2)
    (hk : 0<k) (hi : p≤2^i)
    (hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1)
    (hm : z^(4*b)≤a (Nat.sqrt z))
    (hr : ∀ r∈z.primeFactors, r≠p → r^k<z →
      (Q 3 z*multiplier (p*q*z))^i≤r^b*G p r (z/r)*slots p q z^i) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨r,h₁,h₂,h₃,h₄,_,h₅⟩ := h.slow_required hz hs hf hh hp hl ht he hk hi hj hm rfl
  have hv := Nat.mul_le_mul_right (slots p q z^i) (Nat.mul_le_mul_right (G p r (z/r)) h₄.le)
  exact Nat.not_le_of_lt h₅ (le_trans (hr r h₁ h₂ h₃) hv)

end A211384Rounding
#print axioms A211384Rounding.Peak.slow_gcd_descent
