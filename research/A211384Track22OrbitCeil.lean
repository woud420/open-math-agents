import A211384Track22CofaceSlowEarlier
import A211384Track22CofaceSlowCap
import A211384Track22OrbitDemand

/-!
# A bound starting from any earlier index that covers the deletion by doubling
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_ceil (h : Peak p q (w+1)) (hp : 60≤p) (hq : 60≤q)
    (hw : 24≤w) (hd : Q p (w+1)*k<b*Q p w) (hk : 0<k)
    (hx : 1<x) (he : 20*(2^i*x)≤p*q*(w+1)) (hl : d≤2^i*x) :
    a d*(k*a w)^i≤(b*a (3*w))^i*a x := by
  have hv (t : Nat) (ht : x≤t) (hl : t<2^i*x) :
      Q 2 t*(k*a w)<b*a (3*w) := by
    rw [←Nat.mul_assoc,Nat.mul_comm (Q ..)]
    exact h.slow_cap hp hq hw hk hd (by omega) (by omega)
  have hb : k*a w≤b*a (3*w) := by
    have := Nat.le_mul_of_pos_left x (Nat.pow_pos (by decide : 0<2) (n:=i))
    have hu := h.slow_cap hp hq hw hk hd hx (by omega)
    rw [Nat.mul_comm k, Nat.mul_assoc] at hu
    exact Nat.le_trans (Nat.le_mul_of_pos_left _
      (q_pos (by decide : 0<2) (by omega : 0<x))) (Nat.le_of_lt hu)
  have hu := slow_earlier hx (Nat.pow_pos (by decide : 0<2) (n:=i)) (Nat.le_refl _) hb hv
  have ht := Nat.mul_le_mul_right (a x) hu
  rw [Nat.mul_right_comm,quot] at ht
  exact Nat.le_trans (Nat.mul_le_mul_right _ (term_mono hl)) ht

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_ceil
