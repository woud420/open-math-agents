import A211384ShortSevenTwelve

/-!
# Using a steady prime above the fourfold scale
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {m : ℕ}

theorem seven_first (hm : 2^128 ≤ m) (he : ¬Earlier (14*m))
    (hl : a (7*m)=200*a m) (hu : a (14*m)=400*a m)
    (h₄ : 32*a m ≤ a (4*m)) (h₉ : a (9*m) ≤ 280*a m) (ht : a (12*m)=320*a m) :
    40*a m < a (5*m) ∧ 240*a m < a (9*m) := by
  have hx : a ((27*m+1)/2) ≤ 400*a (4*m) := by
    have := increasing (show (27*m+1)/2<14*m by omega)
    omega
  obtain ⟨u,hp,hr,hl',hu',hs⟩ := A211384AP.Ninth.sample (d:=3) (by decide) (by decide)
    (by omega) (by omega) hx
  have g : Grid u 3 := ⟨by omega,hp,hs⟩
  have h₂ := A211384AP.Three.double_gap (by omega) hp hr
    (hs 2 (by decide) (by decide)) (by omega) he
  have h₂' := prime_multiple hp (by omega)
  have h₃ := g.lt (by decide : 2<3)
  have h₃' := g.dvd (by decide)
  rw [show a 3=4 by decide] at h₃'
  have h₄' := increasing hl'
  have h₅ := increasing (show u<5*m by omega)
  have h₇ := increasing (show 7*m<2*u by omega)
  have h₈ := increasing (show 2*u<9*m by omega)
  have h₁₂ := increasing (show 12*m<3*u by omega)
  have h₁₄ := increasing (show 3*u<14*m by omega)
  have h₆ : mult 3 u ≤ 12 := by
    by_contra! h'
    have hx := Nat.mul_le_mul_right (a u) h'
    rw [←mult_eq] at hx
    omega
  have h₆' : mult 2 u = 6 := by
    by_contra! h'
    have hx := Nat.mul_le_mul_right (a u) (show 9 ≤ mult 2 u by omega)
    rw [←mult_eq] at hx
    omega
  rw [mult_eq 2 u,h₆'] at h₇ h₈
  have h₆'' : mult 3 u = 8 := by
    by_contra! h'
    rw [mult_eq 3 u,show mult 3 u=12 by omega] at h₁₄
    omega
  rw [mult_eq 3 u,h₆''] at h₁₂
  omega

end A211384Short
#print axioms A211384Short.seven_first
