import A211384Track22Raise

/-!
# An unbounded uniform lower bound at every odd prime scale
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def threshold : Nat → Nat
  | 0 => 4
  | k+1 => threshold k * threshold k + 1

theorem threshold_large (k : Nat) : 4+k≤threshold k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have := Nat.le_mul_of_pos_right (threshold k) (by omega : 0<threshold k)
    rw [threshold]
    omega

theorem StrictBefore.odd (h : StrictBefore n) (hp : IsPrime p) (ho : p≠2) (b : Nat) :
    Lower n p (threshold b) b := by
  induction b with
  | zero => exact fun _ _ _ => Nat.zero_le _
  | succ b ih =>
    have hh := threshold_large b
    have hv := Nat.le_mul_of_pos_right (threshold b) (by omega : 0<threshold b)
    exact h.raise hp ho (by omega) (by omega) ih

theorem twoPrime : IsPrime 2 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have := Nat.le_of_dvd (by decide : 0<2) hd
  have := Nat.pos_of_dvd_of_pos hd (by decide : 0<2)
  omega

theorem threePrime : IsPrime 3 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have := Nat.le_of_dvd (by decide : 0<3) hd
  have := Nat.pos_of_dvd_of_pos hd (by decide : 0<3)
  have he : d≠2 := by intro hh;subst d;exact (by decide : ¬2∣3) hd
  omega

theorem StrictBefore.three (h : StrictBefore n) (hb : threshold b≤x) (hl : 3*x<n) :
    b*a x≤a (3*x) := by
  have hh := Nat.mul_le_mul_right (a x) (h.odd threePrime (by decide) b x hb hl)
  rw [quot] at hh
  exact hh

end A211384Rounding
#print axioms A211384Rounding.threshold_large
#print axioms A211384Rounding.StrictBefore.odd
#print axioms A211384Rounding.twoPrime
#print axioms A211384Rounding.threePrime
#print axioms A211384Rounding.StrictBefore.three
