import A211384SuperTripleMain

/-!
# Three prescribed earlier quotients for even triples

At n=2pr use the rows l, 2l, 3l, 9l, t and 2t above r, with
p ≤ 3l, 9l < 4p, 4l < t < 2p. The comparison in this file has
no asymptotic assumptions. In particular, l need not be odd.
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

/-- The times at which all three comparisons are made. -/
def Rows (p l t : ℕ) : Prop := p ≤ 3*l ∧ 9*l < 4*p ∧ 4*l < t ∧ t < 2*p

/-- A large decrease on one of the three indicated rows. -/
def LowRow (r l t B : ℕ) : Prop :=
  B*Q 2 (t*r) < Q 2 r ∨ B*Q 2 (l*r) < Q 2 r ∨ B*Q 3 (3*(l*r)) < Q 3 (l*r)

theorem row_comparison (h : Q x d ≤ B*Q x (y*d)) :
    a (x*d)*a (y*d) ≤ B*a (x*y*d)*a d := by
  have hh := Nat.mul_le_mul_right (a (y*d)) (Nat.mul_le_mul_right (a d) h)
  rwa [mul_Q,mul_right_comm (B*_),mul_assoc B, mul_Q, ←mul_assoc x y] at hh

theorem row_bound (hp : 0<p) (hr : 0<r) (hs : Rows p l t)
    (h : a (2*(2*p*r))*a r ≤ C*(a (2*r)*a (p*r))) (he : ¬LowRow r l t B) :
    a (t*r) ≤ C^2*B^3 * a (2*(l*r)) := by
  unfold LowRow at he
  push Not at he
  obtain ⟨h₁,h₂,h₃⟩ := he
  obtain ⟨hu,hv,_,hw⟩ := hs
  have hl : 0<l := by omega
  have ha := row_comparison h₁
  have hb := row_comparison h₂
  have hc := row_comparison (x:=3) (y:=3) (d:=l*r) h₃
  have hd := increasing (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hw
    (show 0<2 by decide)) hr)
  rw [mul_assoc 2 (2*p)] at hd
  have hg := increasing (Nat.mul_lt_mul_of_pos_right hv hr)
  rw [show 4*p*r=2*(2*p*r) by ring,show 9*l*r=3*3*(l*r) by ring] at hg
  have hh := increasing.monotone (Nat.mul_le_mul_right r hu)
  rw [mul_assoc] at hh
  have hi : a (t*r) ≤ B*C*a (p*r) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (apos (by omega : 0<2*r)) (apos hr))
    calc
      _ = a (2*r)*a (t*r)*a r := by ring
      _ ≤ B*a (2*(2*p*r))*a r*a r := Nat.mul_le_mul_right _
        (ha.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd.le)))
      _ = B*(a (2*(2*p*r))*a r)*a r := by ring
      _ ≤ B*(C*(a (2*r)*a (p*r)))*a r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
      _ = _ := by ring
  have hj : a (p*r) ≤ B^2*C*a (2*(l*r)) := by
    apply Nat.le_of_mul_le_mul_right _
      (Nat.mul_pos (apos (Nat.mul_pos hp hr)) (apos hr))
    calc
      _ = a (p*r)*a (p*r)*a r := by ring
      _ ≤ a (3*(l*r))*a (3*(l*r))*a r := Nat.mul_le_mul_right _ (Nat.mul_le_mul hh hh)
      _ ≤ B*a (2*(2*p*r))*a (l*r)*a r := Nat.mul_le_mul_right _
        (hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hg.le)))
      _ = B*(a (2*(2*p*r))*a r)*a (l*r) := by ring
      _ ≤ B*(C*(a (2*r)*a (p*r)))*a (l*r) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
      _ = B*C*a (p*r)*(a (2*r)*a (l*r)) := by ring
      _ ≤ B*C*a (p*r)*(B*a (2*l*r)*a r) := Nat.mul_le_mul_left _ hb
      _ = _ := by rw [mul_assoc 2 l];ring
  exact hi.trans ((Nat.mul_le_mul_left _ hj).trans_eq (by ring))

theorem rows_force (hp : p.Prime) (hr : r.Prime) (hs : Rows p l t)
    (ha : a (2*(2*p*r)) ≤ G*M (2*p*r))
    (hg : (G*a (2*p))^2*B^3 * a (2*(l*r)) < a (t*r)) :
    LowRow r l t B :=
  by_contra fun hn => hg.not_ge (row_bound hp.pos hr.pos hs (cost Nat.prime_two hp hr ha) hn)

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.row_bound
#print axioms SuperGrowth.Triple.rows_force
