import A211384Track22FinitePowerProductDivisors

/-!
# A prescribed prime row decreases before the cube

For every odd prime p>3 we have 3 | p²−1. If Q_p(p²−1)=a(p)
with no earlier exception, a comparison from 3 to p²−1 crosses the threshold a(p).
-/

namespace A211384Rounding.PowerLoss

variable {p x d y i j c k r n : ℕ}

theorem three_pred_square (hp : p.Prime) (hl : 7 ≤ p) : 3 ∣ p^2-1 := by
  have ht : ¬3 ∣ p := by intro h;have := (Nat.dvd_prime hp).mp h;omega
  rw [←one_pow 2, Nat.pow_two_sub_pow_two]
  rcases (show 3 ∣ p+1 ∨ 3 ∣ p-1 by omega) with h|h
  · exact dvd_mul_of_dvd_left h _
  · exact dvd_mul_of_dvd_right h _

theorem three_cube_chain (hp : p.Prime) (hl : 7 ≤ p)
    (he : Q p (p^2-1) = a p)
    (hn : ¬Earlier (p^3)) :
    5*a p ≤ 4*Q p 3 ∧ Q p (p^2-1) = a p ∧
    ∃ r x, r.Prime ∧ r ≠ p ∧ 3 ∣ x ∧ 1 < x ∧ r*x ∣ p^2-1 ∧
      p*(r*x) ≤ p^3-p ∧ Q p (r*x) ≤ a p ∧ a p < Q p x ∧ Q r (p*x) < Q r x := by
  have hl' := Nat.pow_le_pow_left hl 2
  have hh : 3*p < p^3 := by rw [pow_succ];exact Nat.mul_lt_mul_of_pos_right (by omega) hp.pos
  have hx := above hp.one_lt
  have hg := (price_margin hp hl hh hn).1
  obtain ⟨r,x,hr,hd,hd',h₁,h₂⟩ := orbit_mesh_edge (Q p)
    (three_pred_square hp hl) (by omega : a p+1 ≤ Q p 3) (by omega) (by omega)
  have hx' := Nat.pos_of_dvd_of_pos (Nat.dvd_trans (Nat.dvd_mul_left x r) hd')
    (by omega : 0 < p^2-1)
  have h₄ := Nat.le_of_dvd hx' hd
  refine ⟨hg,he,r,x,prime_iff.mp hr,?_,hd,by omega,hd',?_,by omega,by omega,?_⟩
  · intro h
    subst r
    have hd₁ := (Nat.dvd_mul_right p x).trans hd'
    have h₅ := Nat.dvd_sub (dvd_pow_self p (by decide : 2 ≠ 0)) hd₁
    rw [show p^2-(p^2-1)=1 by omega] at h₅
    exact hp.ne_one (Nat.eq_one_of_dvd_one h₅)
  · have h₅ := Nat.mul_le_mul_left p (Nat.le_of_dvd (by omega : 0 < p^2-1) hd')
    rwa [Nat.mul_sub,Nat.mul_one,←pow_succ'] at h₅
  · have h₅ := Nat.mul_lt_mul_of_pos_right (show Q p (r*x) < Q p x by omega)
      (q_pos (by have := hr.large;omega : 0 < r) hx')
    rw [ratio_swap hx',Nat.mul_comm (Q p x)] at h₅
    exact Nat.lt_of_mul_lt_mul_right h₅

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.three_cube_chain
