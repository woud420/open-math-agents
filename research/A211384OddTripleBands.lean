import A211384OddTripleGrid

/-!
# Many disjoint prime multipliers, with no hypothesis at r
-/

namespace A211384OddTriple.Weighted

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

variable {s t z B e : ℕ}

variable {j i : ℕ}
theorem Base.at_multiplier (h : Base p q r B) (hl₀ : 0<l)
    (hx : Near p x) (hy : Top q l y)
    (ha : mult p r ≤ B*mult p (l*r))
    (hb : mult x (l*r) ≤ B*mult x (y*(l*r))) :
    shared p q r * a ((x*l)*r) ≤ 4*part p q r*B^2*a ((p*l)*r) := by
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


def Band (j i l : ℕ) : Prop := l.Prime ∧ i*j<l ∧ 9*l<10*(i*j)

def Loaded (p q r B l : ℕ) : Prop :=
  B*mult p (l*r)< mult p r ∨ Drops p q r B l

theorem Base.two_bands (h : Base p q r B)
    (hg : (4*part p q r)^2*B^4*a ((p*(10*j))*r) <
      shared p q r ^ 2 * a ((p*j)*r*208/10)) :
    (∀ l, Band j 9 l → Loaded p q r B l) ∨
    (∀ l, Band j 13 l → Loaded p q r B l) := by
  by_contra! he
  obtain ⟨⟨l,hl,he₁⟩,⟨m,hm,he₂⟩⟩ := he
  unfold Loaded Drops at he₁ he₂
  push Not at he₁ he₂
  obtain ⟨ha,x,y,hx,hy,h₁⟩ := he₁
  obtain ⟨hb,u,v,hu,hv,h₂⟩ := he₂
  have hl' := h.at_multiplier hl.1.pos hx hy ha h₁
  have hm' := h.at_multiplier hm.1.pos hu hv hb h₂
  have h₃ := hx.2.1
  have h₄ := hu.2.1
  have h₅ := hl.2.1
  have h₆ := hm.2.2
  have hp := h.hp.pos
  have hj : 0<j := by omega
  have h₇ : p*m ≤ x*l := by
    have hw := Nat.mul_lt_mul_of_pos_right h₃ hl.1.pos
    have hw' := Nat.mul_lt_mul_of_pos_left h₅ hp
    have ht := Nat.mul_lt_mul_of_pos_left h₆ hp
    nlinarith only [hw,hw',ht,Nat.mul_pos hp hj]
  have h₈ : (p*j)*r*208/10≤u*m*r := by
    have hh : p*j*208≤10*(u*m) := by
      have hw := Nat.mul_lt_mul_of_pos_right h₄ hm.1.pos
      have hw' := Nat.mul_lt_mul_of_pos_left hm.2.1 hp
      nlinarith only [hw,hw',Nat.mul_pos hp hj]
    apply Nat.div_le_of_le_mul
    rw [mul_right_comm _ r 208,←mul_assoc 10]
    exact Nat.mul_le_mul_right _ hh
  have h₉ : p*l*r≤p*(10*j)*r :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by have := hl.2.2;omega))
  have hh := increasing.monotone (Nat.mul_le_mul_right r h₇)
  apply hg.not_ge
  calc
    _ ≤ shared p q r^2*a (u*m*r) := Nat.mul_le_mul_left _ (increasing.monotone h₈)
    _ = shared p q r*(shared p q r*a (u*m*r)) := by ring
    _ ≤ shared p q r*(4*part p q r*B^2*a (p*m*r)) := Nat.mul_le_mul_left _ hm'
    _ ≤ shared p q r*(4*part p q r*B^2*a (x*l*r)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh)
    _ = 4*part p q r*B^2*(shared p q r*a (x*l*r)) := by ring
    _ ≤ 4*part p q r*B^2*(4*part p q r*B^2*a (p*l*r)) := Nat.mul_le_mul_left _ hl'
    _ = (4*part p q r)^2*B^4*a (p*l*r) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (increasing.monotone h₉)

end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.Base.two_bands
