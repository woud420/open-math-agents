import A211384Track22FiniteEndSmallModulus
import A211384Track22InterpShiftTwelve

/-!
# Modulus at indices with one or two distinct prime factors
-/
namespace A211384Rounding

variable {p q x n d u v : Nat}

theorem small_scale (hx : 0<x) (hp : 1<p) (hd : p*x≤2*u) :
    p*a x≤3*a u := by
  have hh := Nat.mul_le_mul_right x (show 2*(p/2)≤p by omega)
  rw [Nat.mul_assoc] at hh
  have hv := Nat.le_trans (growth.scale hx (p/2)) (term_mono (by omega : p/2*x≤u))
  have hu := Nat.mul_le_mul_right (a x) (by omega : p≤3*(p/2))
  rw [Nat.mul_assoc] at hu
  exact Nat.le_trans hu (Nat.mul_le_mul_left _ hv)

theorem Prior.small_scale (h : Prior n) (hx : 0<x) (hp : 3≤p)
    (hd : 5*(p*x)≤6*v) (hv : 58≤v) (hn : v<n) :
    3*(p*a x)≤a v := by
  let k := (5*p)/12
  have hh := Nat.mul_le_mul_right x (show 12*k≤5*p by unfold k;omega)
  rw [Nat.mul_assoc,Nat.mul_assoc 5] at hh
  have hu := Nat.mul_le_mul_right (a x) (show p≤4*k by unfold k;omega)
  rw [Nat.mul_assoc] at hu
  have he := Nat.le_trans (growth.scale hx k) (term_mono (by omega : k*x≤v/2))
  have hf := Nat.mul_le_mul_right (a (v/2)) (h.shift_twelve (by omega : 29≤v/2) (by omega))
  rw [quot] at hf
  have := term_mono (by omega : 2*(v/2)≤v)
  omega

theorem Prior.small_two (h : Prior n) (hp : IsPrime p) (hq : IsPrime q)
    (hi : p<q) (hx : 0<x) (hc : ¬ThreeDistinct (p*(q*x))) (hd : p*(q*x)≤2*u)
    (he : 5*(p*(q*x))≤6*v) (hv : 58≤v) (hn : v<n) :
    p*(q*x)*modulus (p*(q*x))≤a u*a v := by
  have hp' := hp.large
  have hq' := hq.large
  have hu := Nat.mul_pos (by omega : 0<q) hx
  have hw := Nat.mul_pos (by omega : 0<p) hx
  have hm := Nat.le_of_dvd (pair_pos (by omega) (by omega) hx)
    (offset_cover_pair hp hq (all_or_extra hp hq (by omega) hc))
  have hl : L p q x*a x≤a (p*x)*a (q*x) := by
    unfold L
    have hh : a x≤Nat.gcd (a (p*x)) (a (q*x)) :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (positive hw)) (Nat.dvd_gcd
        (divides (Nat.dvd_mul_left ..)) (divides (Nat.dvd_mul_left ..)))
    exact Nat.le_trans (Nat.mul_le_mul_left _ hh)
      (Nat.le_of_eq (by rw [Nat.mul_comm,Nat.gcd_mul_lcm]))
  have ha : x≤a x := by
    by_cases hh : x=1
    · subst x;decide
    exact Nat.le_of_lt (above (by omega))
  have hb := A211384Rounding.small_scale hu hp' hd
  rw [Nat.mul_left_comm p q] at he
  have hf := h.small_scale hw (by omega) he hv hn
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<3)
  have hh : modulus (p*(q*x))*x≤a (p*x)*a (q*x) :=
    Nat.le_trans (Nat.mul_le_mul hm ha) hl
  refine Nat.le_trans (Nat.le_of_eq (by ac_rfl :
      3*(p*(q*x)*modulus (p*(q*x)))=3*p*q*(modulus (p*(q*x))*x))) ?_
  apply Nat.le_trans (Nat.mul_le_mul_left _ hh)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl :
    3*p*q*(a (p*x)*a (q*x))=p*a (q*x)*(3*(q*a (p*x)))))
    (Nat.le_trans (Nat.mul_le_mul hb hf) (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.small_scale
#print axioms A211384Rounding.Prior.small_scale
#print axioms A211384Rounding.Prior.small_two
