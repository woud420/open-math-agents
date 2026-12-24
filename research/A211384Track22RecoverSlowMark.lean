import A211384Track22RecoverSlowPrime

/-!
# Charging every marked prime to one of two disjoint growth intervals
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem slow_mark (hp : p.Prime) (hl : 25 ≤ p) (hc : p%9=7)
    (hs : 3*s+1=4*p) (hh : a s < 2*a p)
    (hx : b < p) (hu : Q 3 s ≤ u) :
    a b < a (4*p)-a (4*(p-1)) ∨ a b < u*(a s-a (s-1)) := by
  rcases slow_prime_hit hp hl hc hs hh with hr|hr
  · left
    have hm := Nat.mul_le_mul_right (a (p-1))
      (show Q 4 (p-1)+1 ≤ Q 4 p by omega)
    rw [Nat.add_mul,Nat.one_mul,quot] at hm
    have hv := strict_index (by omega : p-1 < p)
    have ht := Nat.mul_lt_mul_of_pos_left hv (q_pos (by decide : 0 < 4) hp.pos)
    rw [quot] at ht
    have := term_mono (by omega : b ≤ p-1)
    omega
  right
  have hm := old_cost (by decide : 1 < 3) (by omega) hr
  have hr' := Nat.le_mul_of_pos_left (a (s-1)) (show 0 < Q 3 (s-1)-Q 3 s by omega)
  have := strict_index (by omega : b < s-1)
  exact lt_of_lt_of_le (by omega : a b < Q 3 s*(a s-a (s-1))) (Nat.mul_le_mul_right _ hu)

def markedFee (u p : ℕ) :=
  (a (4*p)-a (4*(p-1))) + u*(a ((4*p-1)/3)-a ((4*p-1)/3-1))

theorem FirstTie.slow_marked (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 40 ≤ z) (hu : 2*z ≤ q)
    (hd : Q 2 (3*q) < Q 2 z) (hb : b=(2*z+2)/3)
    (hl : b < p) (ht : 4*p ≤ 3*z) (hm : p.Prime) (hc : p%9=7) :
    a b < markedFee (Q 3 q-1) p := by
  have hn := h.binary.1
  let s := (4*p-1)/3
  have hs : 3*s+1=4*p := by unfold s;omega
  have he := h.slow_base hp (by omega) (by omega) hd
  rw [←hb] at he
  have hw := term_mono (by omega : s ≤ z)
  have hv := term_mono hl.le
  have hg := h.lower_odd (by decide : 3 ≤ 3) (by omega : 2 < s)
    (by omega : 2*s ≤ q) (by omega)
  have hh := slow_mark hm (by omega) hc hs (by omega) hl (by omega : Q 3 s ≤ Q 3 q-1)
  unfold markedFee
  change a b < _ + (Q 3 q-1)*(a s-a (s-1))
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.slow_mark
#print axioms A211384Rounding.LastFall.FirstTie.slow_marked
