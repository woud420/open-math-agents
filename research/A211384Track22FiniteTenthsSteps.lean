import A211384Track22FiniteTenthsOutcome

/-!
# Returning to the stronger endpoints from the exceptional triples
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tenths_modulus (hi : 2≤ i) (hj : i≤j) (hb : 2*b≤k) (hh : 2*(j-i)≤ i)
    (hr : k*a i<b*a j) :
    ∃ d, i<d ∧ d≤j ∧ k*a i<b*d*modulus d := by
  by_contra he
  have hu := small_linear hi hj (b:=b*i) (c:=k*a i) fun d hd hl =>
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_of_lt hd)))
      (Nat.le_of_not_lt fun hv => he ⟨d,hd,hl,hv⟩)
  have hv := Nat.mul_le_mul_right (k*a i) hh
  rw [Nat.mul_assoc] at hv
  have hw := Nat.mul_le_mul_left i (Nat.mul_le_mul_right (a i) hb)
  rw [←Nat.mul_assoc i (2*b),Nat.mul_left_comm i 2,Nat.mul_comm i b,Nat.mul_assoc 2 (b*i)] at hw
  have ha := Nat.mul_lt_mul_of_pos_left hr (by omega : 0 < i)
  rw [←Nat.mul_assoc i b,Nat.mul_comm i b] at ha
  omega

theorem tenths_price (hq : IsPrime q) (hr : IsPrime r) (hx : 0<x)
    (hc : ThreePrimesOnly 2 q r x) (hd : 2*(r*x)≤u) (he : q*(r*x)≤v)
    (hu : a u*a v<b*modulus (2*(q*(r*x)))) :
    a (q*x)*a (r*x)<b*a (2*(q*x)) := by
  have hh := small_mod_three twoPrime hq hr hx hc
  rw [Nat.mul_assoc (modulus _)] at hh
  have hv := Nat.lt_of_le_of_lt (Nat.mul_le_mul (term_mono hd) (term_mono he)) hu
  have ha := Nat.mul_lt_mul_of_pos_right hv (Nat.mul_pos
    (positive (Nat.mul_pos (by have := hq.large;omega : 0<q) hx))
    (positive (Nat.mul_pos (by have := hr.large;omega : 0<r) hx)))
  rw [Nat.mul_assoc b] at ha
  apply Nat.lt_of_mul_lt_mul_left (a:=a (2*(r*x))*a (q*(r*x)))
  exact Nat.lt_of_lt_of_le ha (Nat.le_trans (Nat.mul_le_mul_left _ hh)
    (Nat.le_of_eq (by ac_rfl)))

theorem tenths_thirty (hx : 0<x) (hc : ThreePrimesOnly 2 3 5 x)
    (hd : 30*x≤3*u) (he : 30*x≤2*v) (hu : a u*a v<b*modulus (30*x))
    (hb : 2*b≤a (3*x)) :
    ∃ d, 5*x<d ∧ d≤6*x ∧ a (3*x)*a (5*x)<b*d*modulus d := by
  rw [show 30*x=2*(3*(5*x)) by omega] at hu
  have hh := tenths_price threePrime fivePrime hx hc (by omega) (by omega) hu
  rw [show 2*(3*x)=6*x by omega] at hh
  exact tenths_modulus (by omega) (by omega) hb (by omega) hh

theorem tenths_seventy (hx : 0<x) (hc : ThreePrimesOnly 2 5 7 x)
    (hd : 70*x≤3*u) (he : 70*x≤2*v) (hu : a u*a v<b*modulus (70*x))
    (hb : 2*b≤a (5*x)) :
    ∃ d, 7*x<d ∧ d≤10*x ∧ a (5*x)*a (7*x)<b*d*modulus d := by
  rw [show 70*x=2*(5*(7*x)) by omega] at hu
  have hh := tenths_price fivePrime sevenPrime hx hc (by omega) (by omega) hu
  rw [show 2*(5*x)=10*x by omega] at hh
  exact tenths_modulus (by omega) (by omega) hb (by omega) hh

end A211384Rounding
#print axioms A211384Rounding.tenths_modulus
#print axioms A211384Rounding.tenths_price
#print axioms A211384Rounding.tenths_thirty
#print axioms A211384Rounding.tenths_seventy
