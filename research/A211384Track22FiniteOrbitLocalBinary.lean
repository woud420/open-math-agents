import A211384Track22FiniteOrbitLocalBand

/-!
# Transporting the full lower bound to an exact half-deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_local_binary (h : Peak p q (2*x)) (hi : 3≤ i)
    (hp : 32*(2*i)^2≤p) (hq : 32*(2*i)^2≤q) (hz : w<2*x)
    (hw : 8*(2*i)*(2*x-w)≤w) (hl : i*w≤d) (hu : d≤2*i*w)
    (hm : q*x=m*d) (ho : ¬2∣m) :
    a (2*x)^(i-1)*a (q*x)≤a w^(i-1)*a (q*(2*x)) := by
  have h₀ := Nat.le_mul_of_pos_right (8*(2*i)) (by omega : 0<2*x-w)
  have h₁ := Nat.le_mul_of_pos_left w (by omega : 0< i)
  have hp' := h.pair.left.large
  have hq' := h.pair.right.large
  have h₂ := Nat.mul_pos (by omega : 0<q) (by omega : 0<x)
  have hn : 2*(m*d)<p*q*(2*x) := by
    rw [←hm,Nat.mul_left_comm 2 q,Nat.mul_assoc p]
    exact lt_index hp' (Nat.mul_pos (by omega) (by omega))
  have hh := h.before.row (by decide : 0<2) (Nat.pos_of_mul_pos_right
    (by omega : 0<m*d)) (by omega : 1<d) (.inr ho) hn
  rw [←hm] at hh
  have ha := le_trans (h.orbit_local_band (by omega : 1≤ i) hp hq hz hw hl hu)
    (Nat.mul_le_mul_left _ hh)
  have hb := Nat.mul_le_mul_right (a (q*x)) ha
  rwa [Nat.mul_assoc (a w^_),quot,Nat.mul_left_comm 2 q] at hb

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_local_binary
