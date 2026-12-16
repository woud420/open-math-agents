import A211384GrowthTripleAnchorShifts

/-!
# Controlling three intervals by prime scale comparisons at composite shifts
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}

open A211384Short.Triple
variable {k t s : ℕ}

private theorem chain_join
    (hi : 2*t*q≤r*s) (hj : 2*s+1<2*q)
    (h₀ : mult 2 t*mult 2 q*a (t*q)≤3*a (2*t*q))
    (h₁ : mult 2 r*mult 2 s*a (r*s)≤3*a (2*r*s))
    (h₂ : mult 2 r*mult 2 (2*s+1)*a (r*(2*s+1))≤51*a (2*r*(2*s+1))) :
    (mult 2 t*mult 2 q)*(mult 2 r*mult 2 s)*(mult 2 r*mult 2 (2*s+1))*a (t*q)
      ≤459*a (2*(2*q*r)) := by
  have hf := h₀.trans (Nat.mul_le_mul_left 3 (increasing.monotone hi))
  have hg := h₁.trans (Nat.mul_le_mul_left 3 (increasing.monotone
    (show 2*r*s≤r*(2*s+1) by nlinarith)))
  have hh := h₂.trans (Nat.mul_le_mul_left 51 (increasing.monotone
    (show 2*r*(2*s+1)≤2*(2*q*r) by
      rw [show 2*(2*q*r)=2*r*(2*q) by ring]
      exact Nat.mul_le_mul_left _ hj.le)))
  calc
    _ = mult 2 r*mult 2 (2*s+1)*(mult 2 r*mult 2 s*
        (mult 2 t*mult 2 q*a (t*q))) := by ring
    _ ≤ mult 2 r*mult 2 (2*s+1)*(mult 2 r*mult 2 s*(3*a (r*s))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hf)
    _ = 3*(mult 2 r*mult 2 (2*s+1)*(mult 2 r*mult 2 s*a (r*s))) := by ring
    _ ≤ 3*(mult 2 r*mult 2 (2*s+1)*(3*a (r*(2*s+1)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hg)
    _ = 9*(mult 2 r*mult 2 (2*s+1)*a (r*(2*s+1))) := by ring
    _ ≤ 9*(51*a (2*(2*q*r))) := Nat.mul_le_mul_left _ hh
    _ = _ := by ring

private theorem anchor_quad (hq : 0<q) (hr : 0<r) (ht : 1<t) (he : ¬Decrease (2*(2*q*r)))
    (htr : r≤3*t) (hl : 9*t<4*r)
    (hb : a (2*(2*q*r))*singles 2 q r≤2*pairs 2 q r) :
    9*a (2*(2*q*r))≤4*(mult 2 q*mult 2 r)^2*a (t*q) := by
  have h₀ := super he (x:=3) (y:=3) (d:=t*q) (by decide) (by decide)
    (ht.trans_le (Nat.le_mul_of_pos_right _ hq))
    (.inl (by decide)) (by have := Nat.mul_lt_mul_of_pos_right hl hq;nlinarith)
  have h₁ := increasing.monotone
    (show q*r≤3*(t*q) by have := Nat.mul_le_mul_right q htr;nlinarith)
  have h₂ := increasing.monotone
    (show 3*3*(t*q)≤2*(2*q*r) by have := Nat.mul_lt_mul_of_pos_right hl hq;nlinarith)
  have h₃ := (Nat.mul_le_mul h₁ h₁).trans (h₀.trans (Nat.mul_le_mul_right _ h₂))
  have h₄ : 3*a (2*(2*q*r))≤2*(mult 2 q*mult 2 r)*a (q*r) := by
    rw [pairs,singles,mult_eq 2 q,mult_eq 2 r,show a 2=3 by decide] at hb
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pos _ hq) (pos _ hr))
    convert hb using 1 <;> ring
  apply Nat.le_of_mul_le_mul_right _ (pos _ (by positivity : 0<2*(2*q*r)))
  calc
    _ = 3*a (2*(2*q*r))*(3*a (2*(2*q*r))) := by ring
    _ ≤ _ := Nat.mul_le_mul h₄ h₄
    _ = 4*(mult 2 q*mult 2 r)^2*(a (q*r)*a (q*r)) := by ring
    _ ≤ 4*(mult 2 q*mult 2 r)^2*(a (2*(2*q*r))*a (t*q)) := Nat.mul_le_mul_left _ h₃
    _ = _ := by ring

theorem anchor_chain (hq : 24≤q) (hr : 1119≤r) (ht : 0<t)
    (he : ¬Decrease (2*(2*q*r)))
    (hi : r≤3*t) (hj : 20*t≤7*r)
    (hk : 7*q≤10*s) (hl : 2*s+1<2*q)
    (hm : mult 2 q≤2*(mult 2 s*mult 2 (2*s+1)))
    (hb : a (2*(2*q*r))*singles 2 q r≤2*pairs 2 q r)
    (h₀ : mult 2 t*mult 2 q*a (t*q)≤3*a (2*t*q))
    (h₁ : mult 2 r*mult 2 s*a (r*s)≤3*a (2*r*s))
    (h₂ : mult 2 r*mult 2 (2*s+1)*a (r*(2*s+1))≤51*a (2*r*(2*s+1))) : mult 2 t≤408 := by
  have hq₀ : 0<q := by omega
  have hr₀ : 0<r := by omega
  have h₃ : 2*t*q≤r*s := by
    have := Nat.mul_le_mul_right q hj
    have := Nat.mul_le_mul_right r hk
    nlinarith
  have h₄ := chain_join h₃ hl h₀ h₁ h₂
  have h₅ := anchor_quad hq₀ hr₀ (by omega) he hi (by omega) hb
  have h₆ : 0< mult 2 q := lt_of_lt_of_le (by decide) (mult_lower hq₀ 2)
  have h₇ : 0< mult 2 r := lt_of_lt_of_le (by decide) (mult_lower hr₀ 2)
  have h₈ := pos _ (Nat.mul_pos ht hq₀)
  apply Nat.le_of_mul_le_mul_right _
    (show 0< (mult 2 q*mult 2 r)^2*a (t*q) by positivity)
  calc
    _ = mult 2 q*(mult 2 t*mult 2 q*(mult 2 r)^2*a (t*q)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hm
    _ = 2*((mult 2 t*mult 2 q)*(mult 2 r*mult 2 s)*(mult 2 r*mult 2 (2*s+1))*a (t*q)) := by ring
    _ ≤ 2*(459*a (2*(2*q*r))) := Nat.mul_le_mul_left _ h₄
    _ = 102*(9*a (2*(2*q*r))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₅
    _ = _ := by ring

end A211384GrowthTriple
#print axioms A211384GrowthTriple.anchor_chain
