import A211384Track22FiniteOrbitSpanMust

/-!
# Bounding the larger forced odd prime by the square root of the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_span_size (hx : 1<x) (hh : a (2*x-1)^2<modulus (2*x)) :
    ∃ r s, r∣x ∧ s∣x ∧ ¬2∣r ∧ ¬2∣s ∧ s<r ∧ r<2*s ∧ r^2<2*x := by
  obtain ⟨r,s,⟨hr,hu⟩,⟨hs,hv⟩,ht,hl,he⟩ := orbit_span_must hx hh
  have hc := hr.coprime_of_not_dvd (show ¬r∣s from fun hd=>
    not_le_of_gt hl (Nat.le_of_dvd (by omega : 0<s) hd))
  have ha := Nat.le_of_dvd (by omega : 0<x) (hc.mul_dvd_of_dvd_of_dvd hu hv)
  have hb := Nat.mul_lt_mul_of_pos_left he (by omega : 0<r)
  rw [Nat.mul_left_comm r] at hb
  exact ⟨r,s,hu,hv,odd_prime_not_even hr (by omega),odd_prime_not_even hs (by omega),
    hl,he,by rw [sq];omega⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_span_size
