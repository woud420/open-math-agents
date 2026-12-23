import A211384Track22RecoverOptimalReturn

/-!
# The half-index transfer for arbitrary prime endpoints within a factor of two
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem BestTie.prime_width (h : BestTie n z x y) (hp : x.Prime)
    (hq : y.Prime) (hl : x ≤ y) (hs : 2*s=y-1) (hi : s+3 ≤ x) :
    (a (2*(s+1))-a (2*s)-1)*a (x-1) ≤ a (2*s)+1 ∧
    a (2*(s+1))-a (2*s) ≤ Q 2 s := by
  have hz := h.after_two
  have hx := h.left
  have hy := h.right
  have hx' : 2*z < x := by
    by_contra! hh
    have := (Nat.dvd_prime hp).mp (show 2 ∣ x from ⟨z,by omega⟩)
    omega
  have hv := h.narrow_ratio hx' hl (prime_step (prime_iff.mpr hp) (by omega))
  rw [prime_step (prime_iff.mpr hq) (by omega),←hs,show y+1=2*(s+1) by omega] at hv
  rw [←Nat.sub_sub] at hv
  refine ⟨hv,?_⟩
  have hg := gap (show s ≤ x-1 by omega)
  have he := quot 2 s
  have hh := q_pos (by decide : 0 < 2) (by omega : 0 < s)
  by_contra! hh'
  have ha := Nat.mul_le_mul_right (a (x-1))
    (show Q 2 s ≤ a (2*(s+1))-a (2*s)-1 by omega)
  have hm := Nat.mul_le_mul_left (Q 2 s) (show a s+2 ≤ a (x-1) by omega)
  rw [Nat.mul_add,he] at hm
  omega

theorem BestTie.prime_square (h : BestTie n z x y)
    (ht : 3*(z+1) ≤ y-1) (hg : (y-1)^2 < (n+1)*(z+1)) :
    a (y-1)^2*a z < a x*a y*a (z+1) := by
  have hz := h.after_two
  have hh := h.larger (by omega : z < z+1) (by omega : 2*(z+1) ≤ y-1) ht
    (by rwa [←sq])
  have hi := Nat.mul_lt_mul_of_pos_right hh (positive (by omega : 0 < z))
  rw [Nat.mul_right_comm (a n)] at hi
  rw [sq]
  exact hi.trans_le (Nat.mul_le_mul_right _ h.contact)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.prime_width
#print axioms A211384Rounding.LastFall.BestTie.prime_square
