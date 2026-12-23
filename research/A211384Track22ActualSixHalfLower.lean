import A211384Track22ActualSixHalfClose

/-!
# Removing the midpoint primality hypothesis from the jump interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTilt.odd_window (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hj : (2*z-1).Prime)
    (hl : Q 2 z * a (z-1) < a (n-3)-a (n-4))
    (hh : a (n-3)-a (n-4) ≤ a (3*z-2)+2*Q 2 z) :
    Q 2 (z-1)+1=Q 2 z ∧ Q 2 (3*z-2)=Q 2 z ∧
    a (3*z-2)=a (3*z-3)+1 ∧ a (n-3)-a (n-4)=a (2*z) := by
  rcases h.odd_tight hp hz hu hf hj with ha|ha
  · exact ((h.odd_large hp hz hu hf hj ha).not_ge hh).elim
  have ht := h.six_lower_pair hp hz hu hf hj
  have he : Q 2 (z-1)+1=Q 2 z := by
    by_contra! he
    exact (h.odd_small hp hz hu hf hj ha (by omega)).not_ge hl.le
  have hb := h.odd_short hp hz hu hf hj ha
  have hv := (h.six_extra hp hz hu).2.1
  have hd := congrArg (· * a (z-1))
    (show 3*Q 2 (z-1)=Q 2 z+Q 3 (z-1) by omega)
  rw [Nat.add_mul] at hd
  rw [ha,he] at hb
  have hu' := strict_index (show 3*z-3 < 3*z-2 by omega)
  have hw : a (3*z-2)-a (3*z-3) < 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=Q 2 z)
    rw [Nat.mul_comm (Q 2 z) 2]
    omega
  have hx : a (3*z-2)-a (3*z-3) = 1 := by omega
  rw [hx,Nat.mul_one] at hb
  refine ⟨he,by omega,by omega,?_⟩
  rw [←quot 2 z,prime_step (prime_iff.mpr hp) (by omega),Nat.mul_add,Nat.mul_one]
  omega

theorem FirstTilt.odd_descent (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1))
    (hf : Q 3 (z-1)+3 = Q 3 z) (hj : (2*z-1).Prime) (hc : ¬ (3*z-2).Prime)
    (hl : Q 2 z * a (z-1) < a (n-3)-a (n-4))
    (hh : a (n-3)-a (n-4) ≤ a (3*z-2)+2*Q 2 z) :
    Earlier n := by
  have hn := h.six_eq
  exact ⟨3*z-2,by omega,by omega,hc,by omega,by omega,by
    rw [←a_eq,←a_eq,show 3*z-2-1=3*z-3 by omega]
    exact (h.odd_window hp hz hu hf hj hl hh).2.2.1⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.odd_window
#print axioms A211384Rounding.LastFall.FirstTilt.odd_descent
