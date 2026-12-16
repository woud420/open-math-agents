import A211384Edge18Odd
import A211384Edge18Cross

/-!
# Semiprime obstructions to a first crossing below four
-/
namespace A211384Edge18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
variable {N n p q r d u v z m x y t k C H i B : ℕ}

set_option maxRecDepth 48000
private theorem small_prices (hp : p.Prime) (hl : 37<p) (hu : p≤83) :
    9*a p ≤ if p<48 then 21952 else if p<64 then 38416 else
      if p<79 then 87808 else if p<83 then 131712 else 172480 := by
  rw [←table_eq p (by omega) (by omega)]
  exact (by decide +kernel : ∀ i : Fin 84, 37< i.val → i.val.Prime →
    9*table5 i.val ≤ if i.val<48 then 21952 else if i.val<64 then 38416 else
      if i.val<79 then 87808 else if i.val<83 then 131712 else 172480)
    ⟨p,by omega⟩ hl hp

variable (h : A211384Six18.window 0 15000)
include h

theorem semi83 (hl : FirstLow (p*q)) (hp : p.Prime) (hq : q.Prime)
    (hh : 3≤p) (he : ¬Earlier (2*(p*q))) : 83<p := by
  have hx := three_semi hp hq hh hl.1 hl.2.1 hl.prev he
  by_contra! hu
  have hh₀ := hl.large
  have hq₀ : 600≤q := by have := Nat.mul_le_mul_right q hu;omega
  have hy := (semi_upper hp hq).trans (Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..))
  have hz := Nat.le_of_dvd (Nat.mul_pos (pos _ hp.pos) (pos _ hq.pos)) hy
  have ha := (three_jump hl.1 hl.2.1 hl.prev).2.2.trans (Nat.mul_le_mul_left 9 hz)
  have hb := Nat.mul_le_mul_right (a q) (small_prices hp hx hu)
  rw [mul_assoc] at hb
  have hc := ha.trans hb
  have hpq := Nat.mul_le_mul_right q (show 38≤p by omega)
  have hf (m : ℕ) (hm : 200≤ m) (hh : 4*m≤2*(p*q)) : 28*a m < a (4*m) :=
    four_prior h hm (fun ⟨i,hi,hb⟩ => he ⟨i,by omega,hb⟩)
  have h₁ := hf q (by omega) (by omega)
  have h₂ := hf (4*q) (by omega) (by omega)
  have h₃ := hf (4*(4*q)) (by omega) (by omega)
  split_ifs at hc with h₄ h₅ h₆ h₇
  · have := increasing (show 4*(4*(4*q)) < 2*(p*q) by omega)
    omega
  · have := Nat.mul_le_mul_right q (show 48≤p by omega)
    have h₈ := A211384Low18.sixth_prior h (m:=4*(4*q)) (by omega)
      (fun i h₉ h₁₀ => before_low hl (by omega) (by omega))
      (fun ⟨i,hi,hb⟩ => he ⟨i,by omega,hb⟩)
    have := increasing.monotone (show 6*(4*(4*q)) ≤ 2*(p*q) by omega)
    omega
  · have h₈ := Nat.mul_le_mul_right q (show 65≤p by
      have : p≠64 := by intro e;rw [e] at hp;exact (by decide : ¬ Nat.Prime 64) hp
      omega)
    have h₉ := Nat.mul_le_mul_right (a (4*(4*(4*q))))
      (before_low hl (by omega) (by omega) : 4 ≤ mult 2 (4*(4*(4*q))))
    rw [←mult_eq] at h₉
    have := increasing (show 2*(4*(4*(4*q))) < 2*(p*q) by omega)
    omega
  · have h₈ := Nat.mul_le_mul_right q (show 79≤p by omega)
    rcases le_total q (2^128) with hq'|hq'
    · have := A211384Universal.Budget.effective (z:=4*q) hq₀ hq' (by omega)
      have := increasing (show 4*(4*(4*q)) < 2*(p*q) by omega)
      omega
    have := Mid.double_tenth (m:=4*(4*(4*q))) (by norm_num at hq' ⊢;omega)
      (by omega) (le_refl (2*(p*q))) he
    omega
  have h₈ := Nat.mul_le_mul_right q (show 83≤p by omega)
  have := ten_220 h (m:=4*(4*q)) (by omega) (by omega) he
  have := increasing (show 10*(4*(4*q))<2*(p*q) by omega)
  omega

end A211384Edge18
#print axioms A211384Edge18.semi83
