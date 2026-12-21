import A211384Track22OriginCornerSquare
import A211384Track22OriginCornerRise

/-!
# An earlier denominator requires a strictly larger coprime numerator
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.diagonal_gain (h : Peak p p z) (hx : 1<x) (hl : x<z)
    (hv : 1<v) (hd : v∣lossDiv p p x) :
    Nat.Coprime v (riseNum p p x) ∧ lossDiv p p x<riseNum p p x := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hx' := Nat.zero_lt_of_lt hx
  have hc : Nat.Coprime v (riseNum p p x) :=
    coprime_sub hd (residual_coprime_pair (q_pos hp hx'))
  refine ⟨hc,Nat.lt_of_le_of_ne (h.rise_earlier hx hl) ?_⟩
  intro he
  rw [←he] at hc
  have hg := Nat.dvd_gcd (Nat.dvd_refl _) hd
  rw [hc] at hg
  exact Nat.ne_of_gt hv (Nat.eq_one_of_dvd_one hg)

end A211384Rounding
#print axioms A211384Rounding.Peak.diagonal_gain
