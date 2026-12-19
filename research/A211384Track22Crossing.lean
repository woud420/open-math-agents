import A211384Track22Quotients

/-!
# The original two-sided comparison at a first decrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t : Nat}


def test (p q z : Nat) : Test :=
  ⟨G p q z*(Q p (z-1)*Q q (z-1)*a (z-1)+a (p*q)),
   T p q z, a z, G p q z, a (p*z-1), a (q*z-1), K p z, K q z⟩

/-- The two rows needed from a first decrease. -/
structure Crossing (p q z : Nat) : Prop where
  hp : 1<p
  hq : 1<q
  hz : 3≤z
  drop : Q p (q*z)<Q p z
  previous : Q p (z-1)≤Q p (q*(z-1))

theorem rounded_exact (hp : 1<p) (hz : 3≤z) (hd : d ∣ Q p z) :
    side (a (p*z-1)) (K p z) d (a z)=Q p z := by
  have hk : K p z ∣ Q p z := by
    rw [quotient_formula hp hz]
    exact Nat.dvd_mul_left ..
  rw [side,←quotient_formula hp hz,roundTo,Nat.div_mul_cancel (Nat.lcm_dvd hd hk)]

theorem Crossing.previous_bound (h : Crossing p q z) :
    Q p (z-1)*Q q (z-1)*a (z-1)+a (p*q)≤a (p*q*z) := by
  have hz := h.hz
  have h₀ := Nat.mul_pos (show 0<p by have := h.hp;omega)
    (show 0<q by have := h.hq;omega)
  have ht := Nat.mul_le_mul_right (a (q*(z-1))) h.previous
  rw [quot p (q*(z-1)),←Nat.mul_assoc p q,←quot q (z-1),←Nat.mul_assoc] at ht
  have hl := Nat.mul_lt_mul_of_pos_left (by omega : z-1<z) h₀
  have ha := gap (Nat.le_of_lt hl)
  have hd := Nat.dvd_sub (divides (Nat.dvd_mul_right (p*q) z))
    (divides (Nat.dvd_mul_right (p*q) (z-1)))
  have := Nat.le_of_dvd (show 0<a (p*q*z)-a (p*q*(z-1)) by omega) hd
  omega

theorem Crossing.reserve (h : Crossing p q z) :
    (test p q z).left ≤ H p q z*(Q p z*Q q z*a z) := by
  rw [←pair_eq, Nat.mul_left_comm (H ..), top_value h.hp h.hq h.hz]
  exact Nat.mul_le_mul_left _ h.previous_bound

theorem Crossing.valid (h : Crossing p q z) : (test p q z).fits (a z) := by
  have hh := top_bound h.hp h.hq h.hz h.drop
  have hd : G p q z ∣ Q p z := Nat.gcd_dvd_left ..
  have he : G p q z ∣ Q q z := Nat.gcd_dvd_right ..
  unfold Test.fits
  simp only [test,rounded_exact h.hp h.hz hd,rounded_exact h.hq h.hz he]
  exact Nat.le_trans h.reserve (Nat.mul_le_mul_right _ hh)

theorem Crossing.witness (h : Crossing p q z) (hi : 1<i) (hl : i≤z)
    (hd : d ∣ a i) (hf : ¬(test p q z).fits (proposal a i d z)) :
    z<2*i ∧ a i=a (i-1)+1 ∧ a z-(a i+(z-i))<d :=
  Test.window h.valid growth hi hl hd hf

theorem Crossing.full_iff (h : Crossing p q z) (hi : 1<i) (hl : i≤z) :
    (∃ d, d ∣ a i ∧ ¬(test p q z).fits (proposal a i d z)) ↔
    a i = a (i-1)+1 ∧ ¬(test p q z).fits (unitBound a i z) := by
  have := gap (by omega : i-1≤i)
  exact Test.at_step h.valid (by omega) (gap hl)

end A211384Rounding
#print axioms A211384Rounding.rounded_exact
#print axioms A211384Rounding.Crossing.reserve
#print axioms A211384Rounding.Crossing.valid
#print axioms A211384Rounding.Crossing.witness
#print axioms A211384Rounding.Crossing.full_iff
