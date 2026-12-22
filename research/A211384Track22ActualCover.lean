import A211384Track22ActualPrime
import A211384Track22ActualLevel

/-!
# A smaller composite unit step between two neighboring multiples
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem small_interval_flat (hx : 3 ≤ x) (hp : 0 < p)
    (hw : a (p*x)-a (p*(x-1)) ≤ a (x-1))
    (hm : Q p x*modulus x < a (x-1) + (a (p*x)-a (p*(x-1)))) :
    Q p (x-1) = Q p x := by
  have ha := Nat.mul_le_mul_left (Q p x) (step_le hx)
  have hr := row_gap hp (Nat.sub_le x 1)
  have hi := gap (Nat.sub_le x 1)
  have hq := q_pos hp (show 0 < x by omega)
  rw [Nat.mul_add,quot] at ha
  by_cases hg : Q p (x-1) < Q p x
  · have he := Nat.mul_le_mul_right (a (x-1)) (show Q p (x-1)+1 ≤ Q p x by omega)
    rw [Nat.add_mul,Nat.one_mul,quot] at he
    have hj := Nat.mul_lt_mul_of_pos_left (by omega : a (x-1) < a x) hq
    rw [quot] at hj
    omega
  by_contra hh
  have he := Nat.mul_le_mul_right (a (x-1)) (show Q p x+1 ≤ Q p (x-1) by omega)
  rw [Nat.add_mul,Nat.one_mul,quot] at he
  omega

theorem flat_width (he : Q p (x-1) = Q p x) :
    a (p*x)-a (p*(x-1)) = Q p x*(a x-a (x-1)) := by
  rw [Nat.mul_sub (Q p x),quot,←he,quot]

theorem interval_descent (hx : 26 ≤ x) (hp : 0 < p) (hn : x < n) (hc : ¬x.Prime)
    (hw : a (p*x)-a (p*(x-1)) ≤ a (x-1))
    (hm : Q p x*modulus x < a (x-1) + (a (p*x)-a (p*(x-1))))
    (hs : a (p*x)-a (p*(x-1)) < 2*Q p x) : Earlier n := by
  have he := small_interval_flat (by omega) hp hw hm
  rw [flat_width he,Nat.mul_comm 2] at hs
  have := Nat.lt_of_mul_lt_mul_left hs
  have := gap (Nat.sub_le x 1)
  exact ⟨x,hn,by omega,hc,by omega,by omega,by rw [←a_eq,←a_eq]; omega⟩

theorem FirstTilt.two_neighbors (h : FirstTilt n z (3*z) (3*z))
    (ht : 2*t=3*z+1) (hf : K 3 z*K 3 z ≤ Q 3 z) :
    (Q 3 z-Q 3 (3*z))*a z < a (2*t)-a (2*(t-1)) ∧
      a (2*t)-a (2*(t-1)) < 2*K 3 z*a z := by
  have hz := h.base
  have hu := step_le (show 3 ≤ 3*z by omega)
  have hb := h.square_three.2.2.2.1
  have hh := increases (3*z)
  rw [show 2*(t-1)=3*z-1 by omega,ht]
  exact ⟨by omega,h.wing (by decide) (by omega) (by
    rw [pitch (by decide) (by omega)]; omega) hf⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.small_interval_flat
#print axioms A211384Rounding.LastFall.flat_width
#print axioms A211384Rounding.LastFall.interval_descent
#print axioms A211384Rounding.LastFall.FirstTilt.two_neighbors
