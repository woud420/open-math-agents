import A211384Track22FiniteCofaceSlowRetained

/-!
# The exceptional factor and its required upper bound at the same prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.slow_required (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : 60≤p) (hl : p≤q) (ht : 16≤z.log2.log2) (he : 8*k≤z.log2.log2)
    (hk : 0<k) (hi : p≤2^i)
    (hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1)
    (hm : z^(4*b)≤a (Nat.sqrt z)) (ha : d=25344) :
    ∃ r∈z.primeFactors, r≠p ∧ r^k<z ∧
      r^b<spanRisePart p z r ∧ z<spanRisePart p z r^(2*d) ∧
      spanRisePart p z r*G p r (z/r)*slots p q z^i<
        (Q 3 z*multiplier (p*q*z))^i := by
  obtain ⟨r,hr,hr',ht',hu,hv⟩ := h.slow_exception hz hs hf hh (by omega) hl ht he hj hm ha
  refine ⟨r,hr,hr',ht',hu,hv,?_⟩
  obtain ⟨htp,⟨x,rfl⟩,_⟩ := Nat.mem_primeFactors.mp hr
  have hr' := htp.one_lt
  have hy := Nat.le_self_pow (by omega : k≠0) r
  have hx : 1<x := by
    by_contra! hn
    have := Nat.mul_le_mul_left r hn
    omega
  rw [spanRisePart,Nat.mul_div_cancel_left _ htp.pos]
  exact h.slow_retained hp (by omega) (by omega) hr' hx hi

end A211384Rounding
#print axioms A211384Rounding.Peak.slow_required
