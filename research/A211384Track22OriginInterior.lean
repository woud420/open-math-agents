import A211384Track22OriginOffset

/-!
# Both interior increases together cost fewer than seven preceding quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem area_excess {P V A B : Nat} (ha : A=P*y+x) (hb : B=V*y+w)
    (ht : A*B<P*V*((y+7)*y)) :
    V*x+P*w<7*(P*V) := by
  have he : A*B=P*V*(y*y)+(V*x+P*w)*y+x*w := by rw [ha,hb];grind
  have hu : P*V*((y+7)*y)=P*V*(y*y)+7*(P*V)*y := by grind
  apply Nat.lt_of_mul_lt_mul_right (a:=y)
  omega

theorem interval_decompose (hp : 1<p) (hz : 1<z) :
    a (p*z-1)=Q p (z-1)*a (z-1)+interior p z := by
  rw [quot,interior]
  have := term_mono (prev_index hp hz)
  omega

def ShortInterior (p q z : Nat) :=
  Q q (z-1)*interior p z+Q p (z-1)*interior q z<7*(Q p (z-1)*Q q (z-1))

theorem Peak.area_short (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) : ShortInterior p q z :=
  area_excess (interval_decompose h.pair.left.large h.base)
    (interval_decompose h.pair.right.large h.base) (h.area_high hz hs hf hh)

theorem ShortInterior.left (h : ShortInterior p q z) :
    interior p z<7*Q p (z-1) := by
  unfold ShortInterior at h
  apply Nat.lt_of_mul_lt_mul_left (a:=Q q (z-1))
  rw [Nat.mul_left_comm,Nat.mul_comm (Q q ..) (Q p ..)]
  exact Nat.lt_of_le_of_lt (Nat.le_add_right ..) h

theorem ShortInterior.symm (h : ShortInterior p q z) : ShortInterior q p z := by
  unfold ShortInterior at *
  rwa [Nat.add_comm,Nat.mul_comm (Q q ..) (Q p ..)]

end A211384Rounding
#print axioms A211384Rounding.area_excess
#print axioms A211384Rounding.interval_decompose
#print axioms A211384Rounding.Peak.area_short
#print axioms A211384Rounding.ShortInterior.left
#print axioms A211384Rounding.ShortInterior.symm
