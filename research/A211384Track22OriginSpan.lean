import A211384Track22OriginFit
import A211384Track22JointSpacing

/-!
# Bounding the jump by two earlier doubling quotients across a shifted interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_span (h : Peak 2 q z) (hr : 1<r) (hs : 1<s)
    (ho : ¬2∣r) (ho' : ¬2∣s) (hx : z=r*x) (hy : z=s*y) (hxy : x≤2*y)
    (hp : 1<p) (hd : 1<d) (hv : 2*z≤p*d) (hl : q*y≤m*d) (hu : p*(m*d)≤2*(q*x))
    (hm : 0<m) (ha : ¬2∣p ∨ ¬2∣m) :
    a z≤Q 2 z*a d := by
  have hq := h.pair.right.large
  have hz := h.base
  have h₁ := h.joint_low hr ho hx
  have h₂ := h.joint_low hs ho' hy
  have h₃ := h.before.interp_move (by omega : 0<p) hd hm ha (by omega)
  have h₄ := Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hl))
    (Nat.le_trans h₃ (term_mono hu))
  have h₅ := Nat.mul_le_mul_right (a (q*x)) h₁.2
  have h₆ := Nat.mul_le_mul_right (a (q*y)) h₂.2
  rw [quot] at h₅ h₆
  have h₇ := Nat.mul_le_mul_left q hxy
  rw [Nat.mul_left_comm q 2] at h₇
  have ht := Nat.le_trans h₄ (Nat.le_trans h₅
    (Nat.mul_le_mul_left _ (Nat.le_trans (term_mono h₇) h₆)))
  rw [←Nat.mul_assoc] at ht
  have hb := Nat.le_of_mul_le_mul_right ht (positive (Nat.mul_pos
    (by omega : 0<q) (Nat.pos_of_mul_pos_left (by omega : 0<s*y))))
  apply Nat.le_of_mul_le_mul_left _ (q_pos (by decide : 0<2) (by omega : 0<z))
  rw [quot,←Nat.mul_assoc]
  exact Nat.le_trans (term_mono hv) (by rw [←quot p d];exact Nat.mul_le_mul_right _ hb)

theorem Peak.origin_fifteen_span (h : Peak 2 q (15*t)) (hq : 19≤q) :
    a (15*t)≤Q 2 (15*t)*a (10*t) := by
  have := h.base
  obtain ⟨m,hm,hl,hu⟩ := ceil_mul (by decide : 0<10) (by omega : 0<3*q)
  have hi := Nat.mul_le_mul_right t hl
  have hv := Nat.mul_le_mul_right t (by omega : 3*(m*10)≤2*(5*q))
  rw [Nat.mul_assoc m,Nat.mul_comm 3 q,Nat.mul_assoc q] at hi
  rw [Nat.mul_assoc 3,Nat.mul_assoc m,Nat.mul_assoc 2,Nat.mul_comm 5 q,Nat.mul_assoc q] at hv
  exact h.origin_span (by decide : 1<3) (by decide : 1<5) (by decide) (by decide)
    (by omega : 15*t=3*(5*t)) (by omega : 15*t=5*(3*t)) (by omega) (by decide : 1<3)
    (by omega) (by omega) hi hv hm (.inl (by decide))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_span
#print axioms A211384Rounding.Peak.origin_fifteen_span
