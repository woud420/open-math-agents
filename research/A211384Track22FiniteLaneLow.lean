import A211384Track22FiniteLaneCube

/-!
# Weighted modulus estimates for at most two distinct primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem lane_scale (hx : 0<x) (hp : 3≤p)
    (hd : 5*(p*x)≤6*v) (hb : 12*b≤Q 2 (v/2)) :
    3*b*(p*a x)≤a v := by
  let k := (5*p)/12
  have hh := Nat.mul_le_mul_right x (show 12*k≤5*p by unfold k;omega)
  rw [Nat.mul_assoc,Nat.mul_assoc 5] at hh
  have hu := Nat.mul_le_mul_right (a x) (show p≤4*k by unfold k;omega)
  rw [Nat.mul_assoc] at hu
  have he := Nat.le_trans (growth.scale hx k) (term_mono (by omega : k*x≤v/2))
  have hf := Nat.mul_le_mul_right (a (v/2)) hb
  rw [quot] at hf
  have := term_mono (by omega : 2*(v/2)≤v)
  have hi := Nat.mul_le_mul_left (3*b) (Nat.le_trans hu (Nat.mul_le_mul_left _ he))
  rw [←Nat.mul_assoc (3*b) 4,show 3*b*4=12*b by omega] at hi
  exact Nat.le_trans hi (Nat.le_trans hf this)

theorem lane_two (hp : IsPrime p) (hq : IsPrime q)
    (hi : p<q) (hx : 0<x) (hc : ¬ThreeDistinct (p*(q*x))) (hd : p*(q*x)≤2*u)
    (he : 5*(p*(q*x))≤6*v) (hb : 12*b≤Q 2 (v/2)) :
    b*(p*(q*x))*modulus (p*(q*x))≤a u*a v := by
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
  have hb' := A211384Rounding.small_scale hu hp' hd
  rw [Nat.mul_left_comm p q] at he
  have hf := lane_scale hw (by omega) he hb
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<3)
  have hh : modulus (p*(q*x))*x≤a (p*x)*a (q*x) :=
    Nat.le_trans (Nat.mul_le_mul hm ha) hl
  refine Nat.le_trans (Nat.le_of_eq (by ac_rfl :
      3*(b*(p*(q*x))*modulus (p*(q*x)))=3*b*p*q*(modulus (p*(q*x))*x))) ?_
  apply Nat.le_trans (Nat.mul_le_mul_left _ hh)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl :
    3*b*p*q*(a (p*x)*a (q*x))=p*a (q*x)*(3*b*(q*a (p*x)))))
    (Nat.le_trans (Nat.mul_le_mul hb' hf) (Nat.le_of_eq (by ac_rfl)))

theorem lane_three (hi : 1<d) (hd : d≤2*u)
    (he : 5*d≤6*v) (hv : 4≤v) (hb : 12*b≤Q 2 (v/2))
    (hu : a u*a v<b*d*modulus d) : ThreeDistinct d := by
  apply Classical.byContradiction
  intro hc
  rcases one_or_two hi with ⟨p,y,hp,hy,rfl,hy'⟩|⟨p,q,y,hp,hq,hl,hy,rfl⟩
  · have hh := Nat.mul_le_mul_right y hp.large
    rw [←pitch hp.large hy,modulus_repeated hp hy hy',Nat.one_mul] at hu
    have hg := Nat.mul_le_mul_right (a (v/2)) hb
    rw [quot] at hg
    have ha := term_mono (by omega : 2*(v/2)≤v)
    have hb' := above (by omega : 1<v/2)
    have hf : b*(p*y)≤a v := by
      have hw := Nat.mul_le_mul_left b (by omega : p*y≤12*a (v/2))
      rw [←Nat.mul_assoc b 12,Nat.mul_comm b 12] at hw
      exact Nat.le_trans hw (Nat.le_trans hg ha)
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul hf (term_mono (by omega : y≤u)))
      (Nat.le_of_eq (Nat.mul_comm ..))) hu
  exact Nat.not_lt_of_ge (lane_two hp hq hl hy hc hd he hb) hu

end A211384Rounding
#print axioms A211384Rounding.lane_scale
#print axioms A211384Rounding.lane_two
#print axioms A211384Rounding.lane_three
