import A211384Track22ActualSixHalfLower

/-!
# Two scaled earlier jumps around an arbitrary pair of adjacent upper indices
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem neighbor_balance (ht : p*x ≤ q*y) :
    a (q*y)-a (p*x) + Q p x*(a x-a (x-1)) + Q p x*a (x-1) =
      Q q y*a (y-1)+Q q y*(a y-a (y-1)) := by
  have hl := term_mono ht
  have hi := Nat.mul_le_mul_left (Q p x) (term_mono (Nat.sub_le x 1))
  have hj := Nat.mul_le_mul_left (Q q y) (term_mono (Nat.sub_le y 1))
  rw [quot] at hi hj
  rw [Nat.mul_sub (Q p x),Nat.mul_sub (Q q y),quot,quot]
  omega

theorem neighbor_descent_right (ht : p*x ≤ q*y)
    (hy : 26 ≤ y) (hn : y < n) (hc : ¬y.Prime)
    (hl : u ≤ Q q y) (hh : Q p x ≤ v)
    (hw : a (q*y)-a (p*x)+v*a x < u*a (y-1)+2*u) :
    Earlier n := by
  have he := term_mono ht
  have ha := Nat.mul_le_mul_right (a x) hh
  have hb := Nat.mul_le_mul_right (a y) hl
  rw [quot] at ha hb
  have hk := strict_index (by omega : y-1 < y)
  have hv : u*a y < u*(a (y-1)+2) := by rw [Nat.mul_add,Nat.mul_comm u 2];omega
  have := Nat.lt_of_mul_lt_mul_left hv
  exact ⟨y,hn,by omega,hc,by omega,by omega,by rw [←a_eq,←a_eq];omega⟩

theorem neighbor_descent_left (ht : p*x ≤ q*y)
    (hx : 26 ≤ x) (hn : x < n) (hc : ¬x.Prime)
    (hl : u ≤ Q p x) (hh : Q q y ≤ v)
    (hw : v*a y < a (q*y)-a (p*x)+u*a (x-1)+2*u) :
    Earlier n := by
  have he := term_mono ht
  have ha := Nat.mul_le_mul_right (a y) hh
  have hb := Nat.mul_le_mul_right (a x) hl
  rw [quot] at ha hb
  have hk := strict_index (by omega : x-1 < x)
  have hv : u*a x < u*(a (x-1)+2) := by rw [Nat.mul_add,Nat.mul_comm u 2];omega
  have := Nat.lt_of_mul_lt_mul_left hv
  exact ⟨x,hn,by omega,hc,by omega,by omega,by rw [←a_eq,←a_eq];omega⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.neighbor_balance
#print axioms A211384Rounding.LastFall.neighbor_descent_right
#print axioms A211384Rounding.LastFall.neighbor_descent_left
