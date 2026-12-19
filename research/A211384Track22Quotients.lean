import A211384Track22Growth

/-!
# Exact quotient values and a comparison with the preceding row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t : Nat}


def Q (p z : Nat) := a (p*z)/a z
def K (p z : Nat) := modulus (p*z)/a z
def G (p q z : Nat) := Nat.gcd (Q p z) (Q q z)
def L (p q z : Nat) := Nat.lcm (a (p*z)) (a (q*z))
def H (p q z : Nat) := a (p*q*z)/L p q z
def C (p q z : Nat) := modulus (p*q*z)/L p q z
def T (p q z : Nat) := roundTo (G p q z-1) (C p q z)

theorem quot (p z : Nat) : Q p z*a z=a (p*z) :=
  Nat.div_mul_cancel (divides (Nat.dvd_mul_left z p))

theorem lt_index (hp : 1<p) (hz : 0<z) : z<p*z := by
  have := Nat.mul_lt_mul_of_pos_right hp hz
  rwa [Nat.one_mul] at this

theorem in_modulus (hp : 1<p) (hz : 0<z) : a z ∣ modulus (p*z) :=
  (part_spec (p*z) (p*z) _).mp (Nat.dvd_refl _) z hz
    (lt_index hp hz) (Nat.dvd_mul_left ..)

theorem pitch (hp : 1<p) (hz : 0<z) : K p z*a z=modulus (p*z) :=
  Nat.div_mul_cancel (in_modulus hp hz)

theorem pitch_pos (hp : 1<p) (hz : 0<z) : 0<K p z :=
  Nat.pos_of_mul_pos_right (by rw [pitch hp hz];exact modulus_pos _ : 0<K p z*a z)

theorem quotient_formula (hp : 1<p) (hz : 3≤z) :
    Q p z=(a (p*z-1)/(K p z*a z)+1)*K p z := by
  have hl := lt_index hp (by omega : 0<z)
  apply Nat.eq_of_mul_eq_mul_right (positive (by omega : 0<z))
  rw [quot,Nat.mul_assoc,pitch hp (by omega)]
  exact recurrence (by omega)

theorem q_pos (hp : 0<p) (hz : 0<z) : 0<Q p z :=
  Nat.pos_of_mul_pos_right (by rw [quot];exact positive (Nat.mul_pos hp hz) : 0<Q p z*a z)

theorem pair_pos (hp : 0<p) (hq : 0<q) (hz : 0<z) : 0<L p q z :=
  Nat.lcm_pos (positive (Nat.mul_pos hp hz)) (positive (Nat.mul_pos hq hz))

theorem pair_mod (hp : 1<p) (hq : 1<q) (hz : 0<z) :
    L p q z ∣ modulus (p*q*z) := by
  apply Nat.lcm_dvd
  · rw [Nat.mul_comm p q,Nat.mul_assoc]
    exact in_modulus hq (Nat.mul_pos (by omega) hz)
  rw [Nat.mul_assoc]
  exact in_modulus hp (Nat.mul_pos (by omega) hz)

theorem top_value (hp : 1<p) (hq : 1<q) (hz : 3≤z) :
    H p q z*L p q z=a (p*q*z) := by
  have := lt_index (show 1<p*q from Nat.lt_of_lt_of_le hp
    (Nat.le_mul_of_pos_right _ (by omega : 0<q))) (by omega : 0<z)
  exact Nat.div_mul_cancel (Nat.dvd_trans (pair_mod hp hq (by omega)) (modulus_dvd (by omega)))

theorem pair_eq (p q z : Nat) :
    G p q z*L p q z=Q p z*Q q z*a z := by
  rw [G,L,←quot p z,←quot q z,Nat.lcm_mul_right,←Nat.mul_assoc,Nat.gcd_mul_lcm]

theorem drop_iff (hp : 1<p) (hq : 1<q) (hz : 3≤z) :
    Q p (q*z)<Q p z ↔ H p q z<G p q z := by
  have h₁ := positive (Nat.mul_pos (by omega : 0<q) (by omega : 0<z))
  have h₂ := pair_pos (by omega : 0<p) (by omega : 0<q) (by omega : 0<z)
  have he : Q p (q*z)*a (q*z)=H p q z*L p q z := by
    rw [quot,top_value hp hq hz,Nat.mul_assoc]
  have ht : Q p z*a (q*z)=G p q z*L p q z := by
    rw [pair_eq,Nat.mul_assoc,quot]
  constructor
  · intro hd
    have hh := Nat.mul_lt_mul_of_pos_right hd h₁
    rw [he,ht] at hh
    exact Nat.lt_of_mul_lt_mul_right hh
  intro hd
  have hh := Nat.mul_lt_mul_of_pos_right hd h₂
  rw [←he,←ht] at hh
  exact Nat.lt_of_mul_lt_mul_right hh

theorem top_bound (hp : 1<p) (hq : 1<q) (hz : 3≤z) (hd : Q p (q*z)<Q p z) :
    H p q z ≤ T p q z := by
  have hh := (drop_iff hp hq hz).mp hd
  have hl := pair_pos (by omega : 0<p) (by omega : 0<q) (by omega : 0<z)
  have hi := Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
  have hc : C p q z ∣ H p q z := by
    apply Nat.dvd_of_mul_dvd_mul_right hl
    rw [top_value hp hq hz,C,Nat.div_mul_cancel (pair_mod hp hq (by omega))]
    exact modulus_dvd (by omega)
  have ht := Nat.mul_le_mul_right (C p q z) (Nat.div_le_div_right (c:=C p q z)
    (show H p q z≤G p q z-1 by omega))
  rw [Nat.div_mul_cancel hc] at ht
  exact ht

end A211384Rounding
#print axioms A211384Rounding.quot
#print axioms A211384Rounding.quotient_formula
#print axioms A211384Rounding.pair_eq
#print axioms A211384Rounding.drop_iff
#print axioms A211384Rounding.top_bound
