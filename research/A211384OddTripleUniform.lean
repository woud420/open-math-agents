import A211384OddTripleGcd
import A211384TenthSample
import A211384ShortNinthGrowth

/-!
# Two fixed lower scales or an entire interval of odd prime decreases
-/

namespace A211384OddTriple.Weighted

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

variable {s t z B e : ℕ}

structure Base (p q r B : ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  hr : r.Prime
  hv : mult 2 (p*q*r)=2
  hw : 2 < mult 2 (p*q*r-1)
  hb : 1≤B

def Near (p x : ℕ) : Prop := x.Prime ∧ 45*p<28*x ∧ 5*x<9*p

def Top (q l y : ℕ) : Prop := y.Prime ∧ q<l*y ∧ 9*(l*y)<10*q

def Drops (p q r B l : ℕ) : Prop :=
  ∀ x y, Near p x → Top q l y → B*mult x (y*(l*r)) < mult x (l*r)

theorem Base.one (h : Base p q r B) (hl : l=5 ∨ l=7)
    (hx : Near p x) (hy : Top q l y)
    (ha : mult p r ≤ B*mult p (l*r))
    (hb : mult x (l*r) ≤ B*mult x (y*(l*r))) :
    shared p q r * a ((x*l)*r) ≤ 4*part p q r*B^2*a ((p*l)*r) := by
  have hl₀ : 0<l := by omega
  have hr₀ := h.hr.pos
  have hp₀ := h.hp.pos
  have hy₀ := hy.1.pos
  have hxr := hx.2.2
  have hyr := hy.2.2
  have hu : x*y*l<2*(p*q) := by
    have hh := Nat.mul_lt_mul_of_pos_right hxr (Nat.mul_pos hl₀ hy₀)
    have ht := Nat.mul_lt_mul_of_pos_left hyr hp₀
    nlinarith only [hh,ht]
  have hd := drop_bound h.hp h.hq h.hr h.hv h.hw
  have hh : a (p*r)*a (l*r) ≤ B*a (p*l*r)*a r := by
    have he := Nat.mul_le_mul_right (a r) (Nat.mul_le_mul_right (a (l*r)) ha)
    rw [mul_assoc B,←mult_eq p (l*r),←mul_assoc p] at he
    rw [mult_eq p r,mul_right_comm (mult p r)]
    exact he
  have hh' : a (x*l*r)*a (y*l*r) ≤ B*a (x*y*l*r)*a (l*r) := by
    have he := Nat.mul_le_mul_right (a (l*r)) (Nat.mul_le_mul_right (a (y*(l*r))) hb)
    rw [mul_assoc B,←mult_eq x (y*(l*r))] at he
    rw [mul_assoc x l,mul_assoc y l,mul_assoc (x*y) l,mul_assoc x y,mult_eq x (l*r),
      mul_right_comm (mult x (l*r))]
    exact he
  have hv := (Nat.mul_lt_mul_of_pos_right hu hr₀).trans_eq (mul_assoc ..)
  have hs := hh'.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (increasing.monotone hv.le)))
  have hq' := hy.2.1
  rw [mul_comm l y] at hq'
  have ht := increasing.monotone (Nat.mul_le_mul_right r hq'.le)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pos _ (Nat.mul_pos hp₀ hr₀))
    (Nat.mul_pos (pos _ (Nat.mul_pos (Nat.mul_pos hy₀ hl₀) hr₀)) (pos _ hr₀)))
  calc
    _ = shared p q r*(a (x*l*r)*a (y*l*r))*(a (p*r)*a r) := by ring
    _ ≤ shared p q r*(B*a (2*(p*q*r))*a (l*r))*(a (p*r)*a r) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
    _ = B*(shared p q r*(a (2*(p*q*r))*a r))*(a (p*r)*a (l*r)) := by ring
    _ ≤ B*(4*part p q r*(a (p*r)*a (q*r)))*(B*a (p*l*r)*a r) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) hh
    _ ≤ B*(4*part p q r*(a (p*r)*a (y*l*r)))*(B*a (p*l*r)*a r) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ ht)))
    _ = _ := by ring

theorem Base.cross (h : Base p q r B)
    (ha : mult p r ≤ B*mult p (5*r)) (hb : mult p r ≤ B*mult p (7*r))
    (hs : ¬Drops p q r B 5) (ht : ¬Drops p q r B 7) :
    shared p q r ^ 2 * a ((45*p/4+1)*r) ≤ (4*part p q r)^2*B^4*a ((5*p)*r) := by
  unfold Drops at hs ht
  push Not at hs ht
  obtain ⟨x,y,hx,hy,h₁⟩ := hs
  obtain ⟨u,v,hu,hv,h₂⟩ := ht
  have hl := h.one (.inl rfl) hx hy ha h₁
  have hr := h.one (.inr rfl) hu hv hb h₂
  have hp := hx.2.1
  have hq := hu.2.1
  have hh := increasing.monotone (Nat.mul_le_mul_right r (by omega : p*7≤x*5))
  have ht' := increasing.monotone (Nat.mul_le_mul_right r (by omega : 45*p/4+1≤u*7))
  calc
    _ ≤ shared p q r^2*a (u*7*r) := Nat.mul_le_mul_left _ ht'
    _ = shared p q r*(shared p q r*a (u*7*r)) := by ring
    _ ≤ shared p q r*(4*part p q r*B^2*a (p*7*r)) := Nat.mul_le_mul_left _ hr
    _ ≤ shared p q r*(4*part p q r*B^2*a (x*5*r)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh)
    _ = 4*part p q r*B^2*(shared p q r*a (x*5*r)) := by ring
    _ ≤ 4*part p q r*B^2*(4*part p q r*B^2*a (p*5*r)) := Nat.mul_le_mul_left _ hl
    _ = _ := by rw [mul_comm p 5];ring

end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.Base.one
#print axioms A211384OddTriple.Weighted.Base.cross
