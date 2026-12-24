import A211384Track22RecoverSlowLong

/-!
# A factor of 131072 for every return from the short interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.slow_short (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6 ≤ z) (hu : 2*z ≤ q)
    (hd : Q 2 (3*q) < Q 2 z) (hi : 2*((2*z+2)/3) ≤ i) (hl : 2*i ≤ 3*z) :
    Q 2 ((2*z+2)/3)*Q 2 i < 4*Q 2 z :=
  slow_fall (h.slow_base hp hz (by omega) hd) (h.slow_middle hp hz hu hd) hi hl (by omega)

theorem FirstTie.slow_return (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6630 ≤ z) (hu : 2*z ≤ q)
    (hd : Q 2 (3*q) < Q 2 z) (hi : 2*((2*z+2)/3) ≤ i) (hl : 2*i ≤ 3*z)
    (ht : 3*z ≤ t) (hv : t < 3*q) (he : ¬Earlier n) :
    131072*Q 2 i < Q 2 z ∧ Q 2 z < Q 2 t ∧
      Q 2 z < bothBounds n 2 i (Q 2 i) (t-i) := by
  have hn := h.binary.1
  have hh := h.slow_short hp (by omega) hu hd hi hl
  have hr := double_record
  have hm := h.lower (by decide : 2 ≤ 2) (by decide : 2 < 1473)
    (by omega : 3*1473 ≤ (2*z+2)/3) (by omega)
  have hv' := (Nat.mul_le_mul_right (Q 2 i)
    (by omega : 524288 ≤ Q 2 ((2*z+2)/3))).trans_lt hh
  exact ⟨by omega,(h.binary_band (by omega : z < i) (by omega) ht hv).2.2,
    (h.all_returns (by omega : z < i) (by omega) ht hv he).2.1⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.slow_short
#print axioms A211384Rounding.LastFall.FirstTie.slow_return
