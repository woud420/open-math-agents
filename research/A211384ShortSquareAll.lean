import A211384ShortSquareBase

/-!
# Quadratic growth for every integral dilation of at least twenty
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {m h N : ℕ}

theorem square_of_bound {v : ℕ} (_hm : 0 < m) (hb : h^2≤v)
    (ha : v*a m<a (h*m)) : h^2 < mult h m := by
  rw [mult_eq] at ha
  exact hb.trans_lt (Nat.lt_of_mul_lt_mul_right ha)

theorem square_finite (hm : 600 ≤ m) (hm' : m ≤ 2^127)
    (hh : 20 ≤ h) (hh' : h < 80) (hu : h*m≤N) (he : ¬Earlier N) :
    h^2 < mult h m := by
  have h₁ := Nat.mul_le_mul_right m hh
  have h₂ := A211384Universal.Budget.effective (m:=m) (z:=4*m)
    hm (by norm_num at *;omega) (by omega)
  have h₃ := four_value (m:=4*m) (by omega) (by omega) he
  by_cases h' : h < 72
  · have h₄ := increasing.monotone (show 4*(4*m)≤h*m by omega)
    exact square_of_bound (v:=5184) (by omega) (Nat.pow_le_pow_left (by omega : h≤72) 2)
      (by omega)
  have h₄ := Nat.mul_le_mul_right m (show 72≤h by omega)
  have h₅ := four_value (m:=4*(4*m)) (by omega) (by omega) he
  have h₆ := increasing.monotone (show 4*(4*(4*m))≤h*m by omega)
  exact square_of_bound (v:=6400) (by omega) (Nat.pow_le_pow_left hh'.le 2) (by omega)

theorem square_initial (hm : 2^127 ≤ m) (hh : 20 ≤ h) (hh' : h < 45)
    (hu : h*m≤N) (he : ¬Earlier N) : h^2 < mult h m := by
  have hm' : 600≤ m := by norm_num at hm;omega
  by_cases h₁ : h ≤ 23
  · exact square_of_bound (v:=576) (by omega) ((Nat.pow_le_pow_left h₁ 2).trans (by decide))
      (twenty_base hm (Nat.mul_le_mul_right _ hh) hu he)
  by_cases h₂ : h ≤ 30
  · exact square_of_bound (v:=960) (by omega) ((Nat.pow_le_pow_left h₂ 2).trans (by decide))
      (twenty_three_base hm (Nat.mul_le_mul_right _ (by omega)) hu he)
  by_cases h₃ : h ≤ 36
  · exact square_of_bound (by omega) (Nat.pow_le_pow_left h₃ 2)
      (twenty_six_base hm (Nat.mul_le_mul_right _ (by omega)) hu he)
  exact square_of_bound (v:=1944) (by omega)
    ((Nat.pow_le_pow_left (by omega : h≤44) 2).trans (by decide))
    (thirty_six_base hm (Nat.mul_le_mul_right _ (by omega)) hu he)


theorem square_all (hm : 600 ≤ m) (hh : 20 ≤ h) (hu : h*m≤N) (he : ¬Earlier N) :
    h^2 < mult h m := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    have h₀ := Nat.mul_le_mul_right m hh
    by_cases hl : 80 ≤ h
    · let k := h/4
      have hk : 20 ≤ k := by unfold k;omega
      have hk' : k<h := by unfold k;omega
      have hd := Nat.mul_le_mul_right m (show 4*k≤h by unfold k;omega)
      rw [mul_assoc] at hd
      have ha := ih k hk' hk ((Nat.mul_le_mul_right m hk'.le).trans hu)
      have hb := four_value (m:=k*m) ((show 200≤ m by omega).trans (Nat.le_mul_of_pos_left m (by omega : 0<k)))
        (hd.trans hu) he
      have hc := increasing.monotone hd
      have hs : h^2 ≤ 18*k^2 := by
        have h₁ : h≤4*k+3 := by unfold k;omega
        nlinarith [Nat.pow_le_pow_left h₁ 2]
      rw [mult_eq k m] at hb
      have hf := Nat.mul_lt_mul_of_pos_right ha (pos m (by omega))
      exact square_of_bound (v:=18*k^2) (by omega) hs (by rw [mul_assoc];omega)
    by_cases hl' : m ≤ 2^127
    · exact square_finite hm hl' hh (by omega) hu he
    by_cases hx : h < 45
    · exact square_initial (by omega) hh hx hu he
    let k := 4*h/9
    have hk : 20 ≤ k := by unfold k;omega
    have hk' : k<h := by unfold k;omega
    have hd := Nat.mul_le_mul_right m (show 9*k≤4*h by unfold k;omega)
    rw [mul_assoc,mul_assoc] at hd
    have ha := ih k hk' hk ((Nat.mul_le_mul_right m hk'.le).trans hu)
    have hb := two_ninth (m:=k*m) ((le_of_not_ge hl').trans
      (Nat.le_mul_of_pos_left m (by omega : 0<k))) hd hu he
    have hs : h^2 ≤ 6*k^2 := by
      have h₁ : 4*h≤9*k+8 := by unfold k;omega
      nlinarith [Nat.pow_le_pow_left h₁ 2]
    rw [mult_eq k m] at hb
    have hf := Nat.mul_lt_mul_of_pos_right ha (pos m (by omega))
    exact square_of_bound (v:=6*k^2) (by omega) hs (by rw [mul_assoc];omega)

end A211384Short
#print axioms A211384Short.square_finite
#print axioms A211384Short.square_initial
#print axioms A211384Short.square_all
