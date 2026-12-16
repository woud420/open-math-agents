import A211384ShortTwelve
import A211384APNinthSample

/-!
# Growth across factors of nine quarters and nine halves
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {m n N t : ℕ}

theorem four_ninth (hm : 2^128≤ m) (hb : 9*m≤2*n) : 18*a m<a n := by
  by_contra! hx
  obtain ⟨u,hp,hr,hl,hu,hs⟩ := A211384AP.Ninth.sample (d:=4) (by decide) (by decide)
    ((by decide : 2^127 ≤ 2^128).trans hm) (by omega) hx
  have h₀ := fourth_second ⟨hm.trans hl.le,hp,hs⟩ hr
  have h₁ := Nat.mul_le_mul_right (a u) h₀
  rw [←mult_eq] at h₁
  have := increasing hl
  have := increasing hu
  omega

theorem two_ninth (hm : 2^127≤ m) (hb : 9*m≤4*n) (hn : n≤N) (he : ¬Earlier N) :
    6*a m<a n := by
  by_contra! hx
  obtain ⟨u,hp,hr,hl,hu,hs⟩ := A211384AP.Ninth.sample (d:=2) (by decide) (by decide)
    hm (by omega) hx
  have h₀ := A211384AP.Three.double_gap (by norm_num at hm;omega) hp hr
    (hs 2 (by decide) le_rfl) (hu.trans_le hn) he
  have h₁ := Nat.mul_le_mul_right (a u) h₀
  rw [←mult_eq] at h₁
  have := increasing hl
  have := increasing hu
  omega

theorem nine_versus_two (g : Grid t 9) : 18*mult 2 t < mult 9 t := by
  have h := four_ninth (m:=2*t) (n:=9*t) (by have := g.1;omega) (by omega)
  rw [mult_eq 2 t,mult_eq 9 t,←mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_right h

end A211384Short
#print axioms A211384Short.four_ninth
#print axioms A211384Short.two_ninth
#print axioms A211384Short.nine_versus_two
