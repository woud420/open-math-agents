import A211384Track22OrbitSpanTiny

/-!
# Odd divisors within a factor of two control the doubling quotient at any large multiple
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_odd_pair (h : Prior n) (hh : 2*(q*x)<n)
    (hr : ¬2∣r) (hs : ¬2∣s) (hr' : r∣x) (hs' : s∣x)
    (hl : s<r) (ht : r≤2*s) (hq : 4≤q) (hx : 0<x)
    (hd : 1<d) (he : 24*r*d≤q*x) :
    Q 2 d≤Q 2 (q*x)^4 := by
  have hr₀ := Nat.pos_of_dvd_of_pos hr' hx
  have hs₀ := Nat.pos_of_dvd_of_pos hs' hx
  let u := x/r
  let v := x/s
  have hu : r*u=x := Nat.mul_div_cancel' hr'
  have hv : s*v=x := Nat.mul_div_cancel' hs'
  have hu' := Nat.pos_of_mul_pos_left (show 0<r*u by omega)
  have hi := Nat.mul_lt_mul_of_pos_right hl hu'
  have hj := Nat.mul_le_mul_right u ht
  rw [Nat.mul_assoc] at hj
  have h₁ : u<v := Nat.lt_of_mul_lt_mul_left (by omega : s*u<s*v)
  have h₂ : v≤2*u := Nat.le_of_mul_le_mul_left
    (by rw [Nat.mul_left_comm];omega : s*v≤s*(2*u)) hs₀
  have h₃ := Nat.mul_le_mul_left q (show u+1≤v by omega)
  rw [Nat.mul_succ] at h₃
  have ha : q*x=r*(q*u) := by rw [Nat.mul_left_comm r,hu]
  have hb : q*x=s*(q*v) := by rw [Nat.mul_left_comm s,hv]
  have hc : 24*d≤q*u := by
    apply Nat.le_of_mul_le_mul_left _ hr₀
    rw [←ha,Nat.mul_left_comm,←Nat.mul_assoc]
    exact he
  have h₄ := Nat.mul_le_mul_left q h₂
  rw [Nat.mul_left_comm q 2] at h₄
  exact h.orbit_tiny hh ha hb hr hs (by omega) h₄ (by omega) hd hc

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_odd_pair
