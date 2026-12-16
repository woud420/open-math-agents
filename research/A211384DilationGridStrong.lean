import A211384DilationGridDescent

/-!
# A factor of ten at every divisor of size at least ten
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

open A211384Prong A211384Edge
variable {m h b : ℕ}

theorem global_med {n d H : ℕ} (hx : ∀ t, Grid t d → H ≤ mult d t)
    (hH : d*H≤100000) (hd : 16≤d) (hm : 200 ≤ m)
    (hs : H ≤ 515)
    (hb : 47*d*m ≤ 40*n) : H*a m < a n := by
  by_cases h : 2^128 ≤ m
  · exact Grid.bound hx hH (by omega) h hb
  have h₀ := A211384Edge.forty_three hm (by omega)
  have h₁ := Nat.mul_le_mul_right m hd
  rw [mul_assoc 47] at hb
  have h₂ := global_stable grid_four (by decide) (by decide)
    (by omega : 200 ≤ 4*m) (by decide) (by omega : 47*4*(4*m)≤40*n)
  have := Nat.mul_le_mul_right (a m) hs
  omega

theorem drop_scale_ten (hh : 10 ≤ h) (hd : 8≤h*m) (hv : mult 2 (h*m)=2) :
    10*h < mult h m := by
  have hm : 0 < m := Nat.pos_of_mul_pos_left (by omega : 0 < h*m)
  have h₀ := low_double (by omega) hv
  have hs : ∀ i, 1 ≤ i → i≤h → h≤47*i → ∀ j, 20*h ≤ j*i →
      (∀ u, 200≤u → j*a u < a (2*(h*m)) ∨ ¬u=i*m) → 10*h < mult h m := by
    intro i _ _ hi j hj hg
    have h₁ := Nat.mul_le_mul_right m hi
    rw [mul_assoc] at h₁
    have h₂ := (hg (i*m) (by omega)).resolve_right (by simp)
    have h₃ := Nat.mul_le_mul_right (a m) (mult_lower hm i)
    rw [←mult_eq] at h₃
    have h₄ := (Nat.mul_le_mul_left j h₃).trans_lt h₂
    rw [mult_eq 2 (h*m),hv,mult_eq h m,←mul_assoc,←mul_assoc] at h₄
    have := Nat.lt_of_mul_lt_mul_right h₄
    omega
  by_cases hl : 47≤h
  · let i := 2*h/31
    have hi : 2 ≤ i := by unfold i;omega
    have hh' : 31*i≤2*h := by unfold i;omega
    have hx : 20*h≤450*i := by
      have : 3 ≤ i := by unfold i;omega
      unfold i at *;omega
    apply hs i (by omega) (by omega) (by unfold i;omega) 450 hx
    intro u hu
    by_cases he : u=i*m
    · left
      have := Nat.mul_le_mul_right m hh'
      rw [mul_assoc,mul_assoc] at this
      exact global_31 hu (by rw [he];omega)
    exact .inr he
  have hs' {k j : ℕ} (hk : k ≤ 2*h) (hj : 20*h≤j)
      (hg : j*a m<a (k*m)) : 10*h < mult h m := by
    apply hs 1 (by decide) (by omega) (by omega) j (by omega)
    intro u _
    by_cases he : u=1*m
    · have h₁ := Nat.mul_le_mul_right m hk
      rw [mul_assoc 2] at h₁
      left
      rw [he,one_mul]
      exact hg.trans_le (increasing.monotone h₁)
    exact .inr he
  have hm' : 200 ≤ m := by
    have := Nat.mul_le_mul_right m (show h≤46 by omega)
    omega
  by_cases ht : h=10
  · exact hs' (k:=19) (j:=216) (by omega) (by omega) (global_nineteen hm')
  by_cases ht' : h≤12
  · exact hs' (k:=22) (j:=240) (by omega) (by omega)
      (global_med grid_18 (by decide) (by decide) hm' (by decide) (by omega))
  by_cases ht'' : h≤19
  · exact hs' (k:=26) (j:=396) (by omega) (by omega)
      (global_stable grid_22 (by decide) (by decide) hm' (by decide) (by omega))
  by_cases hq : h≤22
  · exact hs' (k:=31) (j:=450) (by omega) (by omega) (global_31 hm' (by omega))
  by_cases he : 31≤h
  · have hj := global_31 (by omega : 200≤2*m) (by omega : 611*(2*m)≤20*(62*m))
    have hb := A211384Prong.double_le (by omega : 0 < m)
    by_cases hs₁ : h≤45
    · exact hs' (k:=62) (j:=900) (by omega) (by omega) (by omega)
    have ht₁ := global_stable grid_22 (by decide) (by decide) (by omega : 200≤3*m) (by decide)
      (by omega : 47*22*(3*m)≤40*(78*m))
    have h₁ := Nat.mul_le_mul_right (a m) (mult_lower hm 3)
    rw [←mult_eq] at h₁
    exact hs' (k:=78) (j:=1188) (by omega) (by omega) (by omega)
  have hf := global_stable grid_22 (by decide) (by decide) (by omega : 200≤2*m) (by decide)
    (by omega : 47*22*(2*m)≤40*(52*m))
  have hb := A211384Prong.double_le (by omega : 0 < m)
  by_cases hq' : 26≤h
  · exact hs' (k:=52) (j:=792) (by omega) (by omega) (by omega)
  have hq₁ := global_med grid_18 (by decide) (by decide) (by omega : 200≤2*m) (by decide)
    (by omega : 47*18*(2*m)≤40*(44*m))
  by_cases hq₂ : h≤24
  · exact hs' (k:=44) (j:=480) (by omega) (by omega) (by omega)
  have hq₃ := global_med grid_20 (by decide) (by decide) (by omega : 200≤2*m) (by decide)
    (by omega : 47*20*(2*m)≤40*(48*m))
  exact hs' (k:=48) (j:=504) (by omega) (by omega) (by omega)

end A211384Global
#print axioms A211384Global.drop_scale_ten
