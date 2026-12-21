import A211384Track22FiniteOrbitLocalBinaryDescent
import A211384Track22OrbitSpanPair

/-!
# A pair of small odd divisors replaces the exact odd-multiple condition
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_pair_boost (h : Peak p q (2*x)) (hi : 2≤ i)
    (hp : 32*(4*i)^2≤p) (hq : 32*(4*i)^2≤q) (hz : w<2*x)
    (hw : 8*(4*i)*(2*x-w)≤w)
    (hr : ¬2∣r) (hs : ¬2∣s) (hr' : r∣x) (hs' : s∣x)
    (hl : s<r) (ht : r≤2*s) (hb : 192*r*i≤q) :
    a (2*x)^i≤a w^i*Q 2 (q*x) := by
  have h₀ := Nat.le_mul_of_pos_right (8*(4*i)) (by omega : 0<2*x-w)
  have h₁ := Nat.le_mul_of_pos_left w (by omega : 0<4*i)
  have h₂ := Nat.le_self_pow (by decide : (2:Nat)≠0) (4*i)
  have hn : 2*(q*x)<p*q*(2*x) := by
    rw [Nat.mul_left_comm 2 q,Nat.mul_assoc p]
    exact lt_index h.pair.left.large (Nat.mul_pos (by omega) (by omega))
  have ht' : 24*r*(4*i*w)≤q*x := by
    have ha := Nat.mul_le_mul_right x hb
    have hu := Nat.mul_le_mul_left (24*r*(4*i)) hz.le
    exact le_trans (le_of_eq (by ring : 24*r*(4*i*w)=24*r*(4*i)*w))
      (le_trans hu (le_trans (le_of_eq (by ring : 24*r*(4*i)*(2*x)=192*r*i*x)) ha))
  have hd := h.before.orbit_odd_pair hn hr hs hr' hs' hl ht
    (by omega) (by omega) (by omega : 1<4*i*w) ht'
  have ha := h.orbit_local_double (by omega : 0<4*i) hp hq hz hw
  have hh := le_trans ha (Nat.mul_le_mul_left _ hd)
  rw [Nat.mul_comm 4 i,Nat.pow_mul,Nat.pow_mul,←Nat.mul_pow] at hh
  exact Nat.le_of_not_lt fun hu=>not_lt_of_ge hh (Nat.pow_lt_pow_left hu (by decide))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_pair_boost
