import A211384ScaleDilations

/-!
# Simultaneous strict record minima in both coordinates

At a threshold pair u,v, the multiplier Q_v(u) is smaller than
Q_v(i) for every positive i<u. Consequently, writing R=Q_v(u),
  a(i)+(u−i)a(v) ≤ R(a(u)−a(i)).
There is a second, symmetric inequality at v. Moreover the strict
drop for every factorization u=md, m>1, forces Q_m(d) and Q_v(d)
to have a nontrivial common divisor.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 900000

variable {x y u v i j P m k d e : ℕ}

theorem Threshold.minimum (h : Threshold x y P) (hi : 0 < i) (hl : i<x) :
    mult y x<mult y i := by
  have h₀ := h.symm.mult_bound
  have h₁ := h.base hi h.right hl.le le_rfl (by omega)
  rw [mul_comm i y,mult_eq y i,mul_comm (a i),←mul_assoc] at h₁
  have h₂ := Nat.le_of_mul_le_mul_right h₁ (pos _ hi)
  exact Nat.lt_of_mul_lt_mul_left (h₀.trans_le h₂)

theorem Threshold.width (h : Threshold x y P) (hi : 0 < i) (hl : i<x) :
    a i+(x-i)*a y ≤ mult y x*(a x-a i) := by
  have h₀ := Nat.mul_le_mul_right (a i) (h.minimum hi hl)
  rw [Nat.succ_mul,←mult_eq y i] at h₀
  have h₁ : mult i y+(x-i)≤mult x y := by
    have h₂ : ∀ k, mult i y+k≤mult (i+k) y := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h₃ : mult (i+k) y<mult (i+k+1) y :=
          mult_increasing h.right (Nat.lt_succ_self _)
        rw [←Nat.add_assoc,←Nat.add_assoc]
        omega
    simpa [Nat.add_sub_of_le hl.le] using h₂ (x-i)
  have h₂ := Nat.mul_le_mul_right (a y) h₁
  rw [add_mul,←mult_eq i y,←mult_eq x y,mul_comm i y,mul_comm x y,mult_eq y x] at h₂
  rw [Nat.mul_sub]
  omega

theorem Threshold.jump_width (h : Threshold x y P) (hp : 1≤P) :
    a (x-1)+a y≤mult y x*incrementAt x ∧
    a (y-1)+a x≤mult x y*incrementAt y := by
  have hx := h.toBelow.two hp
  have hy := h.symm.toBelow.two hp
  have h₀ := h.width (show 0<x-1 by omega) (by omega)
  have h₁ := h.symm.width (show 0<y-1 by omega) (by omega)
  rw [show x-(x-1)=1 by omega,one_mul] at h₀
  rw [show y-(y-1)=1 by omega,one_mul] at h₁
  exact ⟨h₀,h₁⟩

theorem Threshold.share (h : Threshold x y P) (hx : x=m*d) (hm : 2≤m) :
    1<(mult m d).gcd (mult y d) := by
  have hd : 0<d := Nat.pos_of_mul_pos_left (hx ▸ h.left)
  have h₀ := h.drop hx hm
  have h₁ : mult m d*mult y x=mult m (d*y)*mult y d := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ hd)
    rw [mul_right_comm,←mult_eq m d,←hx,mul_comm (a x),←mult_eq y x,
      mul_assoc,←mult_eq y d,mul_comm y d,←mult_eq m (d*y),hx]
    congr 1
    ring
  have h₂ : mult m d∣mult m (d*y)*mult y d := by rw [←h₁];exact dvd_mul_right ..
  have h₃ := (show 0<m by omega).trans_le (mult_lower (Nat.mul_pos hd h.right) m)
  have h₄ := Nat.gcd_pos_of_pos_left (mult y d) (h₃.trans h₀)
  by_contra! hh
  have h₅ : (mult m d).Coprime (mult y d) := show (mult m d).gcd (mult y d)=1 by omega
  exact h₀.not_ge (Nat.le_of_dvd h₃ (h₅.dvd_of_dvd_mul_right h₂))

theorem Threshold.gap_bound (h : Threshold x y P) (hp : 1≤P) :
    P*(a (x-1)+a y)<a y*incrementAt x ∧
    P*(a (y-1)+a x)<a x*incrementAt y := by
  obtain ⟨h₀,h₁⟩ := h.jump_width hp
  have h₂ := Nat.mul_le_mul_left P h₀
  have h₃ := Nat.mul_le_mul_left P h₁
  rw [←mul_assoc] at h₂ h₃
  exact ⟨h₂.trans_lt (Nat.mul_lt_mul_of_pos_right h.symm.mult_bound (incrementAt_pos h.left)),
    h₃.trans_lt (Nat.mul_lt_mul_of_pos_right h.mult_bound (incrementAt_pos h.right))⟩

end A211384Global
#print axioms A211384Global.Threshold.width
#print axioms A211384Global.Threshold.share
#print axioms A211384Global.Threshold.gap_bound
