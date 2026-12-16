import A211384TriFiveGap

/-!
# A short list of possible quotients a third of the way to a bad step
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

variable {m s q u : ℕ}

theorem sixth_bounds (hm : 13 ≤ m) (hu : Bad (2*(2*m))) (hv : mult 2 (2*m)=2)
    (he : a (2*m)=2*a (2*m-1)+1) (hq : q.Prime) (hs : s=5*q)
    (h : 2*(2*m)-1=5*s) (hmin : ¬Earlier (2*(2*m)))
    (hi : 3*u=2*(2*m-1)) :
    let W := mult 2 u
    let V := mult 3 u
    2*V < 3*mult 2 m ∧ 64*V < 93*W ∧ 93*W*mult 2 m < 62*(mult 2 m+1)*V ∧
    ¬7∣V ∧ (mult 2 m=15 → ¬5∣V) := by
  intro W V
  obtain ⟨_,ha,_,_,hc,_⟩ := five_grid hm hu hv he hq hs h
  obtain ⟨_,_,hw,hy,_⟩ := exact_before (by omega) hu hv he
  have hd : 7∣a s := (by decide : 7∣a 5).trans (term_dvd (by rw [hs];exact dvd_mul_right ..))
  have hx := (five_half hm hu hv he hq hs h hmin).2.2.1
  have h₁ := increasing (show m < u by omega)
  have h₂ := increasing (show 3*s < 2*u by omega)
  have h₃ := increasing (show 2*u < 3*m by omega)
  rw [mult_eq 3 s,hc] at h₂
  have h₄ : V*a u=3*a (2*m-1) := by rw [←mult_eq,hi,mult_eq 2 (2*m-1),hw]
  have h₅ : W*a u=a (2*u) := (mult_eq ..).symm
  have h₆ : mult 2 m*a m=a (2*m) := (mult_eq ..).symm
  have h₇ : 3 ≤ a m := by have := increasing.id_le m;omega
  have h₈ := mult_lower (by omega : 0 < m) 2
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=a m)
    have hv' := Nat.mul_le_mul_left V h₁.le
    rw [mul_assoc,mul_assoc,h₆];omega
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=a u)
    rw [mul_assoc,mul_assoc,h₅,h₄];omega
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=a u)
    rw [mul_right_comm _ (mult 2 m),mul_assoc 93,h₅,mul_assoc _ V,h₄]
    have := increasing (show 2*u+1 < 3*m by omega)
    have := increasing (show 2*u < 2*u+1 by omega)
    have hhh := Nat.mul_le_mul_left (mult 2 m) (show a (2*u)+2 ≤ a (2*m)+a m by omega)
    rw [mul_add,mul_add,h₆] at hhh
    have hg := congrArg (mult 2 m * ·) he
    rw [mul_add,mul_left_comm,mul_one] at hg
    linarith only [hhh,hg,he,h₈]
  constructor
  · intro h'
    have := h'.trans (dvd_mul_right V (a u))
    omega
  intro ht h'
  have := h'.trans (dvd_mul_right V (a u))
  rw [ht] at h₆
  omega

theorem sixth_cases (hm : 13 ≤ m) (hu : Bad (2*(2*m))) (hv : mult 2 (2*m)=2)
    (he : a (2*m)=2*a (2*m-1)+1) (hq : q.Prime) (hs : s=5*q)
    (h : 2*(2*m)-1=5*s) (hmin : ¬Earlier (2*(2*m)))
    (hi : 3*u=2*(2*m-1)) :
    (mult 2 m=11 ∧ mult 2 u=7 ∧ mult 3 u=10) ∨
    (mult 2 u=9 ∧ mult 3 u=13) ∨
    (mult 2 m=15 ∧ mult 2 u=12 ∧ mult 3 u=17) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := sixth_bounds hm hu hv he hq hs h hmin hi
  have h₆ := mult_lower (show 0 < u by omega) 3
  rcases five_split hm hu hv he hq hs h hmin with ⟨ht,_⟩|⟨ht,_⟩
  · rw [ht] at h₁ h₃ ⊢
    clear * - h₁ h₂ h₃ h₄ h₆
    have : mult 3 u ≤ 22 := by omega
    interval_cases mult 3 u <;> omega
  have h₇ := h₅ ht
  rw [ht] at h₁ h₃ ⊢
  clear * - h₁ h₂ h₃ h₄ h₆ h₇
  have : mult 3 u ≤ 22 := by omega
  interval_cases mult 3 u <;> omega

end A211384Edge
#print axioms A211384Edge.sixth_cases
#print axioms A211384Edge.sixth_bounds
