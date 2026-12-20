import A211384Track22FiniteTieBoostChain
import A211384Track22FiniteSquareCharge

/-!
# Bounding the final amplification using the peak loss
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.tie_termination (h : Peak 2 q z) (hu : 0<u) (hr : 3≤r)
    (he : z=r*u) : Q 2 (2*(q*u)) ≤ Q 2 z * Q z q := by
  have hq := h.pair.right.large
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q))
  have hl := Nat.le_mul_of_pos_right q hu
  have ht := Nat.mul_le_mul_right (q*u) hr
  have hh := Nat.mul_le_mul_left (Q 2 (2*(q*u))) (term_mono (by omega : q≤2*(q*u)))
  rw [quot] at hh
  rw [Nat.mul_assoc,quot,Nat.mul_comm z q]
  refine Nat.le_trans hh (Nat.le_trans (term_mono (show 2*(2*(q*u))≤2*(q*z) by
    rw [he,Nat.mul_left_comm q];omega)) ?_)
  rw [←quot]
  exact Nat.mul_le_mul_right _ (Nat.le_of_lt h.loss)

theorem Peak.tie_amplify (h : Peak 2 q z) (hs : TieFlight b k u) (hb : 0<b)
    (hr : 3≤r) (ho : ¬2∣r) (he : z=r*u) (hd : d≤2*(q*b)) (hl : 1<d)
    (hk : 0<k) : Q 2 d^(2^k)*Q 2 z ≤ (Q 2 z^2)^(2^k) * Q z q := by
  obtain ⟨x,_,hx,ha⟩ := h.tie_flight hs hb hr ho he hd
  have ht := (ha.amplify h.before hl).2
  rw [hx hk] at ht
  have hv := Nat.le_trans ht (Nat.mul_le_mul_left _ (h.tie_termination (hs.pos hb) hr he))
  have hz := h.base
  apply Nat.le_of_mul_le_mul_right _ (q_pos (by decide : 0<2) (by omega : 0<z))
  rw [Nat.mul_assoc _ (Q 2 z),←Nat.pow_two,Nat.mul_assoc _ (Q z q),Nat.mul_comm (Q z q)]
  exact hv

end A211384Rounding
#print axioms A211384Rounding.Peak.tie_termination
#print axioms A211384Rounding.Peak.tie_amplify
