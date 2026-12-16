import A211384ShortSquareSmall

/-!
# A quadratic obstruction at every prime factor
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {m h N : ℕ}

theorem six_strict (hm : 600 ≤ m) (hu : 6*m≤N) (he : ¬Earlier N) : 36*a m<a (6*m) := by
  by_cases h : m≤2^127
  · have := A211384Universal.Budget.effective (m:=m) (z:=6*m)
      hm (by norm_num at *;omega) (by omega)
    omega
  let k := (9*m+3)/4
  have h₁ := two_ninth (m:=m) (n:=k) (by omega) (by unfold k;omega)
    (by unfold k;omega) he
  have h₂ := two_ninth (m:=k) (n:=6*m) (by unfold k;omega) (by unfold k;omega) hu he
  omega

theorem even_square (hm : 600 ≤ m) (hh : 2 ≤ h) (hx : h ≠ 4)
    (hu : 2*h*m≤N) (he : ¬Earlier N) : (2*h)^2 < mult (2*h) m := by
  by_cases hl : 10 ≤ h
  · exact square_all hm (by omega) hu he
  have h₀ : h=2 ∨ h=3 ∨ h=5 ∨ h=6 ∨ h=7 ∨ h=8 ∨ h=9 := by omega
  rcases h₀ with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have := four_eighteen (by omega : 200 ≤ m) hu he
    exact (by decide : 16<18).trans_le this
  · exact square_of_bound (by omega) le_rfl (six_strict hm hu he)
  · exact square_of_bound (v:=160) (by omega) (by decide) (ten_free hm hu he)
  · have h₁ := ten_free hm (by omega) he
    have h₂ := increasing (show 10*m<2*6*m by omega)
    exact square_of_bound (v:=160) (by omega) (by decide) (by omega)
  · have hx : ¬Earlier (2*7*m) := fun ⟨i,hi,hb⟩ => he ⟨i,hi.trans_le hu,hb⟩
    exact square_of_bound (v:=200) (by omega) (by decide) (fourteen_floor hm (by omega) hx)
  · have h₁ := four_value (by omega : 200 ≤ m) (by omega) he
    have h₂ := four_value (m:=4*m) (by omega) (by omega) he
    have h₃ := pos m (by omega)
    have h₄ : 256*a m < a (2*8*m) := by rw [show 2*8*m=4*(4*m) by omega];omega
    exact square_of_bound (by omega) le_rfl h₄
  · have h₁ := four_value (by omega : 200 ≤ m) (by omega) he
    have h₂ := four_value (m:=4*m) (by omega) (by omega) he
    have h₃ := increasing (show 4*(4*m)<2*9*m by omega)
    exact square_of_bound (v:=324) (by omega) (by decide) (by omega)

theorem every_square (hh : 2 ≤ h) (hx : h ≠ 4) (hd : 7 ≤ h*m)
    (hv : mult 2 (h*m)=2) (he : ¬Earlier (2*(h*m))) :
    2*h^2 < mult h m := by
  have hm := Nat.pos_of_mul_pos_left (by omega : 0<h*m)
  by_cases hl : 600 ≤ m
  · have hs := even_square hl hh hx (by rw [mul_assoc]) he
    have h₀ : mult (2*h) m = 2*mult h m := by
      apply Nat.eq_of_mul_eq_mul_right (pos m hm)
      rw [←mult_eq,mul_assoc,mul_assoc,←mult_eq,mult_eq 2 (h*m),hv]
    rw [h₀,mul_pow] at hs
    omega
  exact small_square_drop hm (by omega) hd hv he

theorem every_prime (hp : h.Prime) (hd : 7 ≤ h*m) (hv : mult 2 (h*m)=2)
    (he : ¬Earlier (2*(h*m))) : 2*h^2 < mult h m :=
  every_square hp.two_le (fun heq => (by decide : ¬Nat.Prime 4) (heq ▸ hp)) hd hv he

end A211384Short
#print axioms A211384Short.six_strict
#print axioms A211384Short.even_square
#print axioms A211384Short.every_square
#print axioms A211384Short.every_prime
