import A211384CompositeFourth

/-!
# The case of square quotients

Suppose X=Y+1 and X u²−Y v²=1 with v>u. Set d=v−u.
The positive integer r=u−2Yd satisfies r²+Yd(2r−d)=1.
Either u=4Y+1 and v=4Y+3, or r>2Y and u>8Y².
Only the first alternative survives when there are few primes
of multiplicity at most three outside XY.
-/

namespace A211384Composite
open A211384ABC OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2000

variable {X Y u v A B U V D : ℕ}

theorem consecutive_squares (hx : X=Y+1) (hy : 0<Y)
    (he : X*u^2=Y*v^2+1) (hp : 1 < u) :
    (u=4*Y+1 ∧ v=4*Y+3) ∨ 2*X^2 < u := by
  have h₀ : u<v := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_left Y (Nat.pow_le_pow_left h 2)
    rw [hx,add_mul,one_mul] at he
    nlinarith only [hp,he,h₁]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h₀.le
  have hd₀ : 0<d := by omega
  have h₁ : u^2=2*Y*d*u+Y*d^2+1 := by
    rw [hd,hx] at he
    nlinarith only [he]
  have h₂ : 2*Y*d<u := by
    apply Nat.lt_of_mul_lt_mul_right (a:=u)
    rw [←sq]
    omega
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h₂.le
  have hr₀ : 0<r := by omega
  have h₃ : r^2+Y*d*(2*r)=Y*d*d+1 := by
    rw [hr] at h₁
    nlinarith only [h₁]
  rcases lt_trichotomy d (2*r) with h|h|h
  · have h₄ := Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos hy hd₀)
    have := pow_pos hr₀ 2
    omega
  · left
    rw [←h] at h₃
    have : r=1 := by nlinarith
    rw [this] at h hr
    rw [h] at hr hd
    constructor <;> nlinarith only [hd,hr]
  right
  have h₄ := Nat.mul_le_mul_left (Y*d) (show 2*r+1≤d by omega)
  have h₅ := Nat.mul_lt_mul_of_pos_left h hy
  have h₆ : 2*Y<r := by
    apply Nat.lt_of_mul_lt_mul_right (a:=r)
    rw [←sq]
    nlinarith only [h₃,h₄,h₅]
  have h₇ := Nat.mul_lt_mul_of_pos_left (show 4*Y<d by omega) (by omega : 0<2*Y)
  have h₈ := Nat.pow_le_pow_left (show X≤2*Y by omega) 2
  nlinarith only [hr,h₇,h₈,hr₀]

theorem no_fourths (hx : X=Y+1) (hy : 0<Y) (hp : 1 < u)
    (he : X*u^4=Y*v^4+1) (hs : u^2≤2*X^2) : False := by
  rw [show 4=2*2 by decide,pow_mul,pow_mul] at he
  obtain ⟨h₁,h₂⟩ := (consecutive_squares hx hy he
    (one_lt_pow₀ hp (by decide))).resolve_right hs.not_gt
  have h : u<v := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp (by omega)
  have h₃ := Nat.pow_le_pow_left (show u+1≤v by omega) 2
  nlinarith

theorem light_square (hx : X=Y+1) (hy : 0<Y) (ha : A=X*u^2)
    (hb : B=Y*v^2) (he : A=B+1) (hs : X^3≤A)
    (ht : (heightThreshold (1/1000) : ℝ) ≤ L X) :
    A < mass (A*B) (X*Y) 3 ^ 1000 ∨ u=4*Y+1 ∧ v=4*Y+3 := by
  have hX : 1<X := by omega
  have hX' : 0<X := by omega
  have hxA := (Nat.le_self_pow (by decide : 3≠0) X).trans hs
  have hp : 1 < u := by
    by_contra! hn
    have h₀ := Nat.mul_le_mul_left X (Nat.pow_le_pow_left hn 2)
    have := Nat.pow_lt_pow_right hX (by decide : 1<3)
    rw [pow_one] at this
    norm_num at h₀
    omega
  by_cases hm : A < mass (A*B) (X*Y) 3 ^ 1000
  · exact Or.inl hm
  right
  have hsmall := (fourth_case hx hy ha hb he hs
    (ht.trans (lmono hX' hxA)) (le_of_not_gt hm)).1
  have h₁ : u ≤ 2*X^2 := by
    by_contra! h
    have h₂ : X^5≤A := by
      rw [ha,show 5=1+2*2 by decide,pow_add,pow_mul,pow_one]
      exact Nat.mul_le_mul_left X (Nat.pow_le_pow_left (by omega) 2)
    have h₃ := Nat.pow_le_pow_left h₂ 99
    rw [←pow_mul] at h₃
    exact hsmall.not_ge ((Nat.pow_le_pow_right hX' (by decide : 300≤5*99)).trans h₃)
  exact (consecutive_squares hx hy (ha.symm.trans (he.trans (by rw [hb]))) hp).resolve_right h₁.not_gt

end A211384Composite

#print axioms A211384Composite.light_square
