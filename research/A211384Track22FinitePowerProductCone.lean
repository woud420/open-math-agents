import A211384Track22FinitePowerProductDrop

/-!
# The complementary quotient across two indices

For cj=p−1 the smaller quotient Q_c must fall from u to v
if it cannot divide h. The opposite quotient Q_j rises
from x to y. Since vy=ux+h this forces x+h≤v(y−x).
-/

namespace A211384Rounding.PowerLoss

variable {p h c j i r L R x y u v b k : ℕ}

theorem row_factor (hc : c*j=r) (hi : 0 < i) :
    Q c (j*i)*Q j i = Q r i := by
  apply Nat.eq_of_mul_eq_mul_right (positive hi)
  rw [Nat.mul_assoc,quot,quot,←Nat.mul_assoc,hc,quot]

theorem opposite_bill (hh : 0<h) (hv : h < v) (hu : v ≤ u)
    (he : u*x+h=v*y) (hb : v*y=b) :
    v < u ∧ x < y ∧ x+h ≤ v*(y-x) ∧
    (∀ k, y ≤ x+k → y*(x+h) ≤ k*b) := by
  have h₀ : v < u := by
    by_contra! H
    rw [show u=v by omega] at he
    have := Nat.dvd_sub (Nat.dvd_mul_right v y) (Nat.dvd_mul_right v x)
    rw [show v*y-v*x=h by omega] at this
    exact hv.not_ge (Nat.le_of_dvd hh this)
  have h₁ := Nat.mul_le_mul_right x h₀
  rw [Nat.succ_mul] at h₁
  have h₂ := Nat.lt_of_mul_lt_mul_left (show v*x < v*y by omega)
  have h₃ : x+h ≤ v*(y-x) := by rw [Nat.mul_sub];omega
  refine ⟨h₀,h₂,h₃,?_⟩
  intro k hk
  have h₄ := h₃.trans (Nat.mul_le_mul_left v (by omega : y-x ≤ k))
  apply le_trans (Nat.mul_le_mul_left y h₄)
  rw [←hb]
  exact le_of_eq (by ring)

theorem two_greedy_bill (hi : i.Prime) (hl : 7 ≤ i)
    (hh : a i=a (i-1)+1)
    (hx : Q 2 (i-1)=x) (hy : Q 2 i=y)
    (hs : a (2*i-1) < a (2*(i-1))+x) : y ≤ x+2 := by
  have h₁ := step_le (show 3 ≤ 2*i by omega)
  have h₂ := Nat.le_of_dvd (Nat.mul_pos (positive hi.pos) (by decide : 0<3))
    (two_factor_modulus hi)
  rw [Nat.mul_comm i 2] at h₂
  have h₃ : a (2*(i-1))+x=x*a i := by
    rw [←quot,hx,hh,Nat.mul_add,Nat.mul_one]
  by_contra! H
  have h₄ := Nat.mul_le_mul_right (a i) (show x+3 ≤ y by omega)
  rw [Nat.add_mul,←hy,quot,Nat.mul_comm 3] at h₄
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.two_greedy_bill
