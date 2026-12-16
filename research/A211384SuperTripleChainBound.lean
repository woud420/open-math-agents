import A211384SuperTripleBinary

/-!
# Three earlier triple comparisons and a single repeated scale
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Uniform
variable {s : ℕ}

theorem qpos (hx : 0<x) (hy : 0<y) : 0<Q x y := by
  have h := apos (Nat.mul_pos hx hy)
  rw [←mul_Q] at h
  exact Nat.pos_of_mul_pos_right h

theorem square (hu : 0<d) (h : ¬Loss 3 3 B d)
    (h₁ : q*r≤3*d) (h₂ : 9*d≤4*(q*r)) :
    a (q*r)^2 ≤ B*a (4*(q*r))*a d := by
  have h₀ := not_lt.mp (mt (loss_iff (x:=3) (B:=B) hu (by decide : 0<3)).mpr h)
  exact (show a (q*r)^2 ≤ a (3*d)*a (3*d) by
    rw [←sq];exact Nat.pow_le_pow_left (increasing.monotone h₁) 2).trans
      (h₀.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (increasing.monotone h₂))))

theorem short_bound (hq : q.Prime) (hr : r.Prime) (hq' : 3≤q) (ht : 0<t)
    (hy : Nat.Prime (2*s+1)) (hl : 3*r≤4*s) (hu : 2*s+1≤2*r)
    (ht₀ : q≤3*t) (ht₁ : 8*t≤3*q)
    (ha : a (4*(q*r)) ≤ G*M (2*q*r)) (he : ¬Loss 3 3 B (t*r))
    (h₁ : Balanced 2 t r B) (h₂ : Balanced 2 q s B) (h₃ : Balanced 2 q (2*s+1) B) :
    Q 2 t ≤ 54*B^4*G^2 := by
  have hr' := hr.pos
  have hs : 0<s := by omega
  have hh : Q 2 r ≤ Q 4 s := by
    apply Nat.le_of_mul_le_mul_right _ (apos hs)
    rw [mul_Q]
    have h := Nat.mul_le_mul_left (Q 2 r) (increasing.monotone (show s≤r by omega))
    rw [mul_Q] at h
    exact h.trans (increasing.monotone (by omega))
  have hs₀ : 2*t*r≤q*s := by
    have := Nat.mul_le_mul_right r ht₁
    have := Nat.mul_le_mul_left q hl
    nlinarith
  have hc := stack hq.pos hr.pos hs ht hu hy hs₀ h₁ h₂ h₃
  have hd := square (Nat.mul_pos ht hr.pos) he (by
    rw [←mul_assoc];exact Nat.mul_le_mul_right _ ht₀ : q*r≤3*(t*r))
    (by rw [←mul_assoc,←mul_assoc];exact Nat.mul_le_mul_right _ (by omega))
  have hu' := even_total hq hr hq' ha
  have hf := Nat.mul_le_mul
    ((Nat.mul_le_mul_right (a (t*r)) (Nat.mul_le_mul_left _ hh)).trans hc) hd
  have hg := hf.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hu')
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu')))
  have hp := Nat.mul_pos (qpos (show 0<2 by decide) hq.pos)
    (qpos (show 0<2 by decide) hr.pos)
  apply Nat.le_of_mul_le_mul_right _
    (Nat.mul_pos (pow_pos (Nat.mul_pos hp (apos (Nat.mul_pos hq.pos hr.pos))) 2)
      (apos (Nat.mul_pos ht hr.pos)))
  convert hg using 1 <;> ring

end Uniform

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.short_bound
