import A211384SuperTripleCost

/-!
# Allowing a bounded loss in every prime comparison
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

/-- The scale t limits how much error can accumulate below N. -/
def Large (N t B : ℕ) : Prop :=
  ∃ u v d, u.Prime ∧ v.Prime ∧ (u≠2 ∨ v≠2) ∧
    t≤d ∧ u*v*d<N ∧ B*Q u (v*d)<Q u d

def W (t B i : ℕ) := a i*B^(i/t)

theorem wpos (hb : 0<B) (hx : 0<x) : 0<W t B x :=
  Nat.mul_pos (apos hx) (Nat.pow_pos hb)

theorem wmono (hb : 0<B) : Monotone (W t B) :=
  fun _ _ h => Nat.mul_le_mul (increasing.monotone h)
    (Nat.pow_le_pow_right hb (Nat.div_le_div_right h))

theorem wgap (hb : 0<B) (hxy : x≤y) (h : C*a x<a y) :
    C*W t B x < W t B y := by
  unfold W
  rw [←mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos hb)).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (Nat.div_le_div_right hxy)))

theorem power_gap (hx : 2≤x) (hy : 2≤y) (ho : x≠2 ∨ y≠2) (ht : 0<t) (hd : t≤d) :
    x*d/t + y*d/t + 1 ≤ x*y*d/t + d/t := by
  have h : x+y+1 ≤ x*y := by nlinarith [show 5≤x+y by omega]
  have hi := Nat.mul_le_mul_right d h
  rw [add_mul,add_mul,one_mul] at hi
  have h₁ := Nat.div_mul_le_self (x*d) t
  have h₂ := Nat.div_mul_le_self (y*d) t
  have h₃ : 1 ≤ d/t := Nat.div_pos hd ht
  have h₄ : x*d/t+y*d/t ≤ x*y*d/t :=
    (Nat.le_div_iff_mul_le ht).mpr (by rw [add_mul];omega)
  omega

theorem atom (he : ¬Large N t B) (ht : 0<t) (hb : 0<B) (hp : p.Prime)
    (hq : q.Prime) (ho : p≠2 ∨ q≠2) (hd : t≤d) (hl : p*q*d<N) :
    W t B (p*d)*W t B (q*d) ≤ W t B (p*q*d)*W t B d := by
  have h₀ : Q p d ≤ B * Q p (q*d) :=
    le_of_not_gt fun h => he ⟨p,q,d,hp,hq,ho,hd,hl,h⟩
  have h₁ := Nat.mul_le_mul_right (a (q*d)) (Nat.mul_le_mul_right (a d) h₀)
  rw [mul_Q, mul_right_comm (B*_),mul_assoc B, mul_Q, ←mul_assoc p q] at h₁
  have h₂ := Nat.pow_le_pow_right hb (power_gap hp.two_le hq.two_le ho ht hd)
  unfold W
  calc
    _ = a (p*d)*a (q*d)*B^(p*d/t+q*d/t) := by rw [pow_add]; ring
    _ ≤ B*a (p*q*d)*a d*B^(p*d/t+q*d/t) := Nat.mul_le_mul_right _ h₁
    _ = a (p*q*d)*a d*B^(p*d/t+q*d/t+1) := by rw [pow_succ];ring
    _ ≤ a (p*q*d)*a d*B^(p*q*d/t+d/t) := Nat.mul_le_mul_left _ h₂
    _ = _ := by rw [pow_add];ring

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.power_gap
#print axioms SuperGrowth.Triple.atom
