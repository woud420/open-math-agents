import A211384ShortTen

/-!
# Overlapping grids at twice and three times the sample
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {m t u : ℕ}

theorem overlap_double (g : Grid t 9) (h : mult 9 t ≤ 107)
    (h₂ : 6 ≤ mult 2 t) :
    ∃ u, Grid u 4 ∧ 2*t<u ∧ 4*u<9*t ∧
      mult 2 u=6 ∧ mult 3 u=8 ∧ mult 4 u=12 ∧
      6*a t < a u ∧ 12*a u < 107*a t := by
  have h₀ := (show 128≤2^128 by decide).trans g.1
  have h₁ := Nat.mul_le_mul_right (a t) h
  have h₃ := Nat.mul_le_mul_right (a t) h₂
  rw [←mult_eq] at h₁ h₃
  have h₄ := increasing (show t<2*t by omega)
  have h₅ : 2^128 ≤ 2*t := by have := g.1;omega
  obtain ⟨u,hp,hl,ht,hs⟩ := A211384Tenth.sample (m:=2*t) (n:=9*t) (d:=4)
    (H:=107) (by decide) (by decide) ((by decide : 2^127 ≤ 2^128).trans h₅)
    (by omega) (by omega)
  have gu : Grid u 4 := ⟨h₅.trans hl.le,hp,hs⟩
  have ha := increasing hl
  have hb := increasing ht
  have hc := gu.dvd (by decide)
  rw [show a 4=6 by decide] at hc
  have hd := grid_four u gu
  have he := Nat.lt_of_mul_lt_mul_right (show mult 4 u*a u<18*a u by rw [←mult_eq];omega)
  have hf : mult 4 u = 12 := by omega
  have hg := (gu.short (by decide : 3≤4)).dvd (by decide)
  rw [show a 3=4 by decide] at hg
  have hh := gu.lt (by decide : 3<4)
  have hi := (gu.short (by decide : 3≤4)).lt (by decide : 2<3)
  have hj := prime_multiple hp (by omega)
  have hk := mult_lower hp.pos 2
  have hm : mult 2 u ≠ 3 :=
    fun h' => fourth_middle (by omega) hp h' (hs 2 (by decide) (by decide)) (.inr hf)
      (hs 4 (by decide) le_rfl)
  rw [mult_eq 4 u,hf] at hb
  exact ⟨u,gu,hl,ht,by omega,by omega,hf,by omega,by omega⟩

theorem overlap_triple (g : Grid t 9) (h : mult 9 t ≤ 107)
    (h₂ : 6 ≤ mult 2 t) :
    mult 6 t < 72 := by
  obtain ⟨u,_,hl,_,_,hu,_,_,ha⟩ := overlap_double g h h₂
  have hb := increasing (show 6*t<3*u by omega)
  rw [mult_eq 3 u,hu] at hb
  exact Nat.lt_of_mul_lt_mul_right (show mult 6 t*a t<72*a t by rw [←mult_eq];omega)


theorem low_grid_twin (g : Grid t 9) (h : mult 9 t ≤ 107)
    (hl : m < 5*t) (hu : 9*t<2*m) (_he : mult 2 m=2)
    (hw : 4*a (m-1)≤3*a m) : mult 2 t=3 := by
  have h₀ := (show 128≤2^128 by decide).trans g.1
  have h₁ := prime_multiple g.2.1 (by omega)
  have h₂ := mult_lower g.2.1.pos 2
  by_contra! hh
  obtain ⟨u,_,hs,ht,h₃,h₄,_,_,_⟩ := overlap_double g h (by omega)
  have h₅ := increasing.monotone (show 2*u ≤ m-1 by omega)
  have h₆ := increasing (show m<3*u by omega)
  rw [mult_eq 2 u,h₃] at h₅
  rw [mult_eq 3 u,h₄] at h₆
  omega

end A211384Short
#print axioms A211384Short.low_grid_twin
#print axioms A211384Short.overlap_double
#print axioms A211384Short.overlap_triple
