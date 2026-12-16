import A211384UniversalNumerator
import A211384ShortTen

/-!
# The product quotient relative to the lcm

At x,y let C=gcd(a x,a y), L=lcm(a x,a y), H=a(x*y)/L.
H contains the dilation across gcd(x,y). For each split x=m*d, y=k*e
it must also contain the part of Q_(m*k)(d*e) absent from Q_m(d) Q_k(e).
This latter condition matters even when x,y are coprime.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {x y m d k e r j P : ℕ}

/-- Multiplicative excess over the lcm of the two terms. -/
def excess (x y : ℕ) := a (x*y)/(a x).lcm (a y)

theorem excess_eq (x y : ℕ) :
    excess x y * (a x).lcm (a y) = a (x*y) :=
  Nat.div_mul_cancel (Nat.lcm_dvd (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..)))

theorem excess_pos (hx : 0<x) (hy : 0<y) : 0<excess x y :=
  Nat.pos_of_mul_pos_right ((excess_eq x y).symm ▸ pos _ (Nat.mul_pos hx hy))

theorem excess_swap (x y : ℕ) : excess x y=excess y x := by
  rw [excess,excess,mul_comm x y,Nat.lcm_comm]

theorem excess_product (x y : ℕ) :
    (a x).gcd (a y) * a (x*y) = excess x y * (a x*a y) := by
  rw [←excess_eq, mul_left_comm, Nat.gcd_mul_lcm]

theorem excess_support (hx : 0<x) (hy : 0<y) :
    mult (x.gcd y) (x.lcm y) ∣ excess x y := by
  have h₀ := Nat.lcm_dvd (term_dvd (Nat.dvd_lcm_left x y))
    (term_dvd (Nat.dvd_lcm_right x y))
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.lcm_pos (pos _ hx) (pos _ hy))
  rw [excess_eq,←Nat.gcd_mul_lcm x y,mult_eq (x.gcd y) (x.lcm y)]
  exact Nat.mul_dvd_mul_left _ h₀

theorem excess_gcd (hx : 0<x) (hy : 0<y) : x.gcd y ≤ excess x y :=
  (mult_lower (Nat.lcm_pos hx hy) _).trans
    (Nat.le_of_dvd (excess_pos hx hy) (excess_support hx hy))

theorem excess_lower (hx : 0<x) (hy : 0<y) :
    x.gcd y * (a x).lcm (a y) ≤ a (x*y) :=
  (Nat.mul_le_mul_right _ (excess_gcd hx hy)).trans_eq (excess_eq ..)

theorem strict_lcm (hx : 0<x) (hy : 0<y) (hc : ¬x.Coprime y) :
    (a x).lcm (a y) < a (x*y) := by
  have h₀ := Nat.gcd_pos_of_pos_left y hx
  have h₁ : x.gcd y≠1 := hc
  simpa using (Nat.mul_lt_mul_of_pos_right (show 1<x.gcd y by omega)
    (Nat.lcm_pos (pos _ hx) (pos _ hy))).trans_le (excess_lower hx hy)

theorem decade_floor (hm : 200 ≤ m) : 81^j*a m ≤ a (10^j*m) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc,pow_succ',mul_assoc]
    apply (Nat.mul_le_mul_left 81 ih).trans
    have h₀ := A211384Short.ten_eighty (m:=10^j*m)
      (hm.trans (Nat.le_mul_of_pos_left _ (by positivity)))
    rw [mult_eq 10] at h₀ ⊢
    exact Nat.mul_le_mul_right _ (Nat.lt_of_mul_lt_mul_right h₀)

theorem decade_mult (hm : 200 ≤ m) (hr : r*10^j≤k) : r*81^j ≤ mult k m := by
  apply Nat.le_of_mul_le_mul_right _ (pos _ (by omega : 0 < m))
  rw [←mult_eq, mul_assoc]
  apply (Nat.mul_le_mul_left _ (decade_floor hm)).trans
  have h₀ := Nat.mul_le_mul_right (a (10^j*m)) (mult_lower
    (Nat.mul_pos (by positivity) (by omega : 0 < m) : 0<10^j*m) r)
  rw [←mult_eq,←mul_assoc] at h₀
  exact h₀.trans (increasing.monotone (Nat.mul_le_mul_right _ hr))

theorem excess_decade (hx : 0<x) (hy : 0<y) (hm : 200 ≤ x.lcm y)
    (hr : r*10^j ≤ x.gcd y) : r*81^j ≤ excess x y :=
  (decade_mult hm hr).trans (Nat.le_of_dvd (excess_pos hx hy) (excess_support hx hy))

theorem excess_cross (hx : 0<x) (hy : 0<y) (hd : x=m*d) (he : y=k*e) :
    mult (m*k) (d*e) ∣ excess x y * (mult m d*mult k e) := by
  have hd₀ := Nat.pos_of_mul_pos_left (hd ▸ hx : 0 < m*d)
  have he₀ := Nat.pos_of_mul_pos_left (he ▸ hy : 0<k*e)
  have h₀ : (a x).lcm (a y) ∣ mult m d * mult k e * a (d*e) := by
    apply Nat.lcm_dvd
    · rw [hd,mult_eq m d,mul_assoc]
      exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right (term_dvd (dvd_mul_right ..)) _)
    rw [he,mult_eq k e,mul_comm (mult m d),mul_assoc]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right (term_dvd (dvd_mul_left ..)) _)
  apply Nat.dvd_of_mul_dvd_mul_right (pos _ (Nat.mul_pos hd₀ he₀))
  rw [←mult_eq, show m*k*(d*e)=x*y by rw [hd,he];ring,←excess_eq,mul_assoc]
  exact Nat.mul_dvd_mul_left _ h₀

theorem excess_factor (hx : 0<x) (hy : 0<y) (hd : x=m*d) :
    mult m (d*y) ∣ excess x y * mult m d := by
  have h₀ : mult 1 y=1 := by rw [mult,one_mul,Nat.div_self (pos _ hy)]
  simpa only [mul_one,h₀] using excess_cross hx hy hd (one_mul y).symm

theorem Below.excess_bound (h : Below x y P) :
    P * excess x y < (a x).gcd (a y) := by
  have h₀ := h.small
  rw [←excess_eq,←Nat.gcd_mul_lcm (a x) (a y),←mul_assoc] at h₀
  exact Nat.lt_of_mul_lt_mul_right h₀

theorem LightPair.excess_bound (h : LightPair x y) :
    incrementAt x*incrementAt y * excess x y ≤ (a x).gcd (a y) := by
  have h₀ := h.small
  have hx := h.left
  have hy := h.right
  rw [←excess_eq,←Nat.gcd_mul_lcm (a x) (a y),←mul_assoc] at h₀
  exact Nat.le_of_mul_le_mul_right h₀ (Nat.lcm_pos (pos _ (by omega)) (pos _ (by omega)))

end A211384Global
#print axioms A211384Global.strict_lcm
#print axioms A211384Global.excess_decade
#print axioms A211384Global.excess_cross
#print axioms A211384Global.excess_factor
#print axioms A211384Global.Below.excess_bound
#print axioms A211384Global.LightPair.excess_bound
