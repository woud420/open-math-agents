import A211384Odd21Pair
import A211384Track20Eight

namespace A211384Odd22
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}


open A211384Reflect19.Aligned

/-- A single neighbouring divisor ensures the first product identity and
an upper bound at the product of the two predecessors. -/
theorem left_bound (hu : Bad n) (hq : q∣n) (hs : p-1∣n-1)
    (hp : p.Prime) (hp' : 3≤p) (hq' : 3≤q) (hpr : q.Prime)
    (hc : a (p*q)≤a p*a q) :
    a ((p-1)*q)=a (p-1)*a q ∧
    a ((p-1)*(q-1))≤a (p-1)*a (q-1) := by
  have h₀ : (a (p-1)).Coprime (a q) := by
    have h₁ : (a (n-1)).Coprime (a n) := by rw [hu.2.2.2.2]; simp
    exact (h₁.of_dvd_left (term_dvd hs)).of_dvd_right (term_dvd hq)
  have h₁ := h₀.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right (p-1) q))
    (term_dvd (dvd_mul_left q (p-1)))
  have h₂ := (increasing (Nat.mul_lt_mul_of_pos_right (show p-1<p by omega) hpr.pos)).trans_le hc
  have hh := pos _ (show 0<p-1 by omega)
  have h₃ := pos _ hpr.pos
  have h₄ := pos _ (Nat.mul_pos (show 0<p-1 by omega) hpr.pos)
  have h₅ := Nat.le_of_dvd h₄ h₁
  have ht : a ((p-1)*q)=a (p-1)*a q := by
    rw [OMA.A211384.prime_increment p hp' hp,add_mul,one_mul] at h₂
    by_contra! h
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt (h₅.lt_of_ne (Ne.symm h)))
      (Nat.dvd_sub h₁ (dvd_refl _))
    have := Nat.le_mul_of_pos_left (a q) hh
    omega
  have h₆ := increasing (Nat.mul_lt_mul_of_pos_left (show q-1<q by omega)
    (show 0<p-1 by omega))
  have h₇ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₆)
    (Nat.dvd_sub (term_dvd (dvd_mul_right (p-1) q)) (term_dvd (dvd_mul_right (p-1) (q-1))))
  refine ⟨ht,?_⟩
  rw [ht,OMA.A211384.prime_increment q hq' hpr,mul_add,mul_one] at h₆ h₇
  omega

/-- A strict product gain at a divisor d of x forces a decrease on the way to xy. -/
theorem side (hx : 0<x) (hy : 0<y) (hd : d∣x) (hd' : 0<d)
    (hh : a (x*y)≤a x*a y) (hg : a d*a y<a (d*y)) :
    Cross (x/d) y d := by
  by_contra he
  have hx' := Nat.div_mul_cancel hd
  have hm : 0<x/d := Nat.pos_of_mul_pos_right (show 0<x/d*d by omega)
  have h := A211384Track20.side_product hm hy hd' he
  rw [mul_right_comm (x/d),hx',mul_comm y d] at h
  have h₀ := Nat.mul_lt_mul_of_pos_left hg (pos _ hx)
  have h₁ := Nat.mul_le_mul_right (a d) hh
  rw [mul_assoc,mul_comm (a y)] at h₁
  exact h₀.not_ge (h.trans h₁)

theorem mixed_side (hx : 0<x) (hy : 0<y) (hd : d∣x) (hr : r∣y)
    (hh : a (x*y)≤a x*a y) (hg : a (d*r)< mult r x*mult d y) :
    Cross (x/d) (y/r) (d*r) := by
  by_contra he
  have hp := Nat.pos_of_dvd_of_pos hd hx
  have hq := Nat.pos_of_dvd_of_pos hr hy
  have ix := Nat.div_mul_cancel hd
  have iy := Nat.div_mul_cancel hr
  have hm : 0<x/d := Nat.pos_of_mul_pos_right (show 0<x/d*d by omega)
  have hn : 0<y/r := Nat.pos_of_mul_pos_right (show 0<y/r*r by omega)
  have h := A211384Track20.side_product hm hn (Nat.mul_pos hp hq) he
  rw [show x/d*(d*r)=r*x by rw [←mul_assoc,ix,mul_comm],
      show y/r*(d*r)=d*y by rw [mul_left_comm,iy],
      show x/d*(y/r)*(d*r)=x*y by rw [mul_mul_mul_comm,ix,iy],
      mult_eq r x,mult_eq d y,mul_mul_mul_comm] at h
  have h₀ := Nat.mul_lt_mul_of_pos_right hg (Nat.mul_pos (pos _ hx) (pos _ hy))
  have h₁ := Nat.mul_le_mul_right (a (d*r)) hh
  rw [mul_comm (a x*a y) (a (d*r))] at h₁
  exact h₀.not_ge (h.trans h₁)

end A211384Odd22
#print axioms A211384Odd22.left_bound
#print axioms A211384Odd22.side
#print axioms A211384Odd22.mixed_side
