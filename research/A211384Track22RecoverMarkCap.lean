import A211384Track22RecoverMarkHalf

/-!
# A small doubling quotient at all three inputs of the forced drop
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

/-- The product along the two doubling edges stays in a factor four of the record.
Each factor is at most four times that record divided by any common lower bound. -/
theorem cap_pair (ha : a z < 2*a p) (hb : a (4*p) < 2*a (2*z))
    (hm : d ≤ Q 2 p) (hn : d ≤ Q 2 (2*p)) :
    d*Q 2 p < 4*Q 2 z ∧ d*Q 2 (2*p) < 4*Q 2 z := by
  have hh := Nat.mul_le_mul_left (Q 2 (2*p)*Q 2 p) ha.le
  rw [Nat.mul_left_comm _ 2, Nat.mul_assoc (Q 2 (2*p)) _ (a p),quot,quot,
    show 2*(2*p)=4*p by omega] at hh
  have hg : Q 2 (2*p)*Q 2 p < 4*Q 2 z := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a z)
    rw [Nat.mul_assoc 4,quot]
    omega
  refine ⟨(Nat.mul_le_mul_right _ hn).trans_lt hg,?_⟩
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_left _ hm).trans_lt hg

structure SlowLoss (n z q : ℕ) : Prop where
  first : FirstTie n z (2*z) (3*q)
  prime : q.Prime
  high : 6630 ≤ z
  wide : 2*z ≤ q
  drop : Q 2 (3*q) < Q 2 z

theorem SlowLoss.mark_cap (h : SlowLoss n z q) (hb : b=(2*z+2)/3)
    (hp : b < p) (hl : 4*p+2 ≤ 3*z) (ht : 3*t=2*p+1)
    (hm : d ≤ Q 2 b) (hg : d ≤ Q 2 p) (hd : d ≤ Q 2 (2*p)) :
    d*Q 2 p < 4*Q 2 z ∧ d*Q 2 (2*p) < 4*Q 2 z ∧ d*Q 2 t < 4*Q 2 z := by
  have hz := h.high
  have hu := h.wide
  have hn := h.first.binary.1
  have ha := h.first.slow_base h.prime (by omega) (by omega) h.drop
  have hh := h.first.slow_middle h.prime (by omega) hu h.drop
  have he := cap_pair (ha.trans_le (Nat.mul_le_mul_left _
    (term_mono (by omega : (2*z+2)/3 ≤ p)))) ((term_mono (by omega : 4*p ≤ 3*z)).trans_lt hh) hg hd
  have hf := h.first.slow_short h.prime (by omega) hu h.drop (by omega : 2*((2*z+2)/3) ≤ 3*t)
    (by omega)
  have hw := h.first.lower (by decide : 2 ≤ 2) (by omega : 2 < t) (le_refl _) (by omega)
  rw [←hb] at hf
  exact ⟨he.1,he.2,(Nat.mul_le_mul hm (by omega : Q 2 t ≤ Q 2 (3*t))).trans_lt hf⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.cap_pair
#print axioms A211384Rounding.LastFall.SlowLoss.mark_cap
