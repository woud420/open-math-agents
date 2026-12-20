import A211384Track22FiniteCofaceSlowRadius

/-!
# Descent from bounding the exceptional factors at subpolynomial primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.slow_exception (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : 3≤p) (hl : p≤q) (ht : 16≤z.log2.log2) (he : 8*k≤z.log2.log2)
    (hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1)
    (hm : z^(4*b)≤a (Nat.sqrt z)) (ha : d=25344) :
    ∃ r∈z.primeFactors, r≠p ∧ r^k<z ∧
      r^b<spanRisePart p z r ∧ z<spanRisePart p z r^(2*d) := by
  obtain ⟨r,hr,hp',ht',hu,hv⟩ := h.slow_root hz hs hf hh hp hl hj hm ha
  exact ⟨r,hr,hp',lt_of_le_of_lt (Nat.pow_le_pow_left ht' k) (slow_radius_small hz ht he),hu,hv⟩

theorem Peak.slow_exception_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : 3≤p) (hl : p≤q) (ht : 16≤z.log2.log2) (he : 8*k≤z.log2.log2)
    (hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1)
    (hm : z^(4*b)≤a (Nat.sqrt z)) (ha : d=25344)
    (hv : ∀ r∈z.primeFactors, r≠p → r^k<z →
       spanRisePart p z r≤r^b ∨ spanRisePart p z r^(2*d)≤z) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨r,hr,hp',ht',h₁,h₂⟩ := h.slow_exception hz hs hf hh hp hl ht he hj hm ha
  exact (hv r hr hp' ht').elim (Nat.not_le_of_lt h₁) (Nat.not_le_of_lt h₂)

end A211384Rounding
#print axioms A211384Rounding.Peak.slow_exception
#print axioms A211384Rounding.Peak.slow_exception_descent
