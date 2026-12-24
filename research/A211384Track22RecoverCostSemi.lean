import A211384Track22RecoverJumpRequired
import A211384Track22FiniteSquareTripling

/-!
# An upper bound at the endpoint from a semiprime jump
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.cost_semi (h : FirstTie n z x y) (hi : i < n)
    (hr : r.Prime) (hs : s.Prime) (hl : r < s) (he : i=r*s) :
    modulus i ≤ 4*a (i/2) := by
  by_cases hh : r=2
  · subst r i
    have ht := semi_mod twoPrime (prime_iff.mpr hs)
    rw [show a 2=3 by decide] at ht
    rw [show 2*s/2=s by omega]
    omega
  have ho := offset_not_even (odd_prime_not_even (prime_iff.mpr hr)
    (by have := hr.two_le;omega)) (odd_prime_not_even (prime_iff.mpr hs)
    (by have := hr.two_le;omega))
  have ht := offset_semi h.prior (prime_iff.mpr hr) (prime_iff.mpr hs)
    (by omega : r*s=2*(i/2)+1) (by omega)
  rwa [show 2*(i/2)+1=i by omega] at ht

theorem FirstTie.cost_endpoint (h : FirstTie n z x y) (hj : RestJump z t i)
    (hl : 2*t ≤ 3*z) (hh : LiftProduct i) :
    a t < 72*(t-z)*a (i/2) ∧ Q 2 (t/2) < 72*(t-z) := by
  obtain ⟨r,s,hr,hs,ha,he,_⟩ := hh
  have hn := h.floor
  have hx := hj.left
  have hy := hj.right
  have hm := h.cost_semi (by omega : i < n) hr hs ha he
  have hg := step_le (by have := h.after_two;omega : 3 ≤ i)
  have hv := hj.jump.trans_le (Nat.mul_le_mul_left _
    (by omega : a i-a (i-1) ≤ 4*a (i/2)))
  rw [←Nat.mul_assoc,Nat.mul_right_comm 18,show 18*4=72 by decide] at hv
  refine ⟨hv,?_⟩
  have ht := (term_mono (show 2*(t/2) ≤ t by omega)).trans_lt
    (hv.trans_le (Nat.mul_le_mul_left _ (term_mono (by omega : i/2 ≤ t/2))))
  rw [←quot 2 (t/2)] at ht
  exact Nat.lt_of_mul_lt_mul_right ht

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.cost_semi
#print axioms A211384Rounding.LastFall.FirstTie.cost_endpoint
