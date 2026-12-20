import A211384Track22FiniteCofaceTailException

/-!
# Descent without a qualifying greedy factor in the short prime range
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tail_weight_pos (hr : r∈tailFront p z) : 0<tailWeight z r :=
  Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos
    (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hr).1).1.pos)

theorem Peak.tail_exception (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hc : ¬Nat.Prime z) (hl : p≤q) (hu : 16≤jointBits z) (hd : 0<d) (hd' : d≤z^tailGoal z)
    (hk : 0<k) (hv : (2*z.log2.log2+12)*(16*k^2)≤z.log2) :
    TailException p q z k d := by
  obtain ⟨l,hl',e,he,hm,hr,_⟩ := h.tail_rate hz hs hf hh hc hu hd hd'
  obtain ⟨r,h₁⟩ := cut_positive hm (Nat.pow_pos (by omega))
    (fun _ hi=>tail_weight_pos (hl' hi)) (fun _ hi=>tail_weight_pos (he hi))
  obtain ⟨h₂,h₃,_,h₄⟩ := hr r h₁
  obtain ⟨h₅,_,h₆⟩ := Finset.mem_filter.mp (hl' h₁)
  have hh' := Nat.dvd_trans h₃ (Nat.gcd_dvd_left ..)
  refine ⟨r,h₅,h₆,h.tail_short hz hs hf hh hl hk hv (hl' h₁),_,h₂,
    Nat.dvd_trans h₃ (Nat.gcd_dvd_right ..),hh',?_⟩
  intro t ht ht'
  exact tail_pair_witness (Nat.zero_lt_of_lt h.pair.left.large) (Nat.zero_lt_of_lt h.pair.right.large)
    (by omega) hd ht (h₄ t ht ht') hh' he

theorem Peak.tail_exception_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hl : p≤q) (hu : 16≤jointBits z) (hd : 0<d) (hd' : d≤z^tailGoal z)
    (hk : 0<k) (hv : (2*z.log2.log2+12)*(16*k^2)≤z.log2)
    (ht : ¬TailException p q z k d) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc (fun hf=>ht (h.tail_exception hz hs hf hh hc hl hu hd hd' hk hv))

end A211384Rounding
#print axioms A211384Rounding.tail_weight_pos
#print axioms A211384Rounding.Peak.tail_exception
#print axioms A211384Rounding.Peak.tail_exception_descent
