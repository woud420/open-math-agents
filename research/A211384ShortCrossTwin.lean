import A211384ShortCrossNine

/-!
# A prime pair is forced by a smaller ninth quotient before a drop
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {m t n : ℕ}

theorem twin_pair (g : Grid t 9) (hb : mult 2 t=3) (hn : 2*t<n) (he : ¬Earlier n) :
    (2*t-1).Prime ∧ a (2*t-1)=3*a (t-1)+1 := by
  have h₀ := (show 128≤2^128 by decide).trans g.1
  have h₁ := OMA.A211384.prime_increment t (by omega) g.2.1
  have h₂ := increasing (show 2*(t-1)<2*t-1 by omega)
  have h₃ := increasing (show 2*t-1<2*t by omega)
  rw [mult_eq 2 (t-1),g.2.2 2 (by decide) (by decide),hb] at h₂
  rw [mult_eq 2 t,hb] at h₃
  have h₄ : a (2*t)≠a (2*t-1)+1 := by
    intro h
    apply he
    refine ⟨2*t,hn,by omega,?_,by omega,by omega,h⟩
    intro hp
    rcases (Nat.dvd_prime hp).mp (dvd_mul_right 2 t) with h|h <;> omega
  rw [mult_eq 2 t,hb] at h₄
  refine ⟨?_,by omega⟩
  by_contra! h
  apply he
  refine ⟨2*t-1,by omega,by omega,h,by omega,by omega,?_⟩
  rw [show 2*t-1-1=2*(t-1) by omega,mult_eq 2 (t-1),g.2.2 2 (by decide) (by decide),hb]
  omega

theorem twin_four (g : Grid t 9) (hb : mult 2 t=3) (hd : mult 4 t < 34) :
    mult 4 t=18 := by
  have h₀ := (show 128≤2^128 by decide).trans g.1
  have h₁ := (g.short (by decide : 4≤9)).dvd (by decide)
  rw [show a 4=6 by decide] at h₁
  have h₂ := grid_four t (g.short (by decide))
  have h₃ := increasing (show 2*(t-1)<2*t-1 by omega)
  have h₄ := increasing (show 2*t-1<2*t by omega)
  have h₅ := increasing (show 4*(t-1)<2*(2*t-1) by omega)
  have h₆ := increasing (show 2*(2*t-1)<4*t by omega)
  have h₇ := OMA.A211384.prime_increment t (by omega) g.2.1
  have h₈ : t-1 ≤ a (t-1) := increasing.id_le _
  rw [mult_eq 2 (t-1),g.2.2 2 (by decide) (by decide),hb] at h₃
  rw [mult_eq 2 t,hb] at h₄
  rw [mult_eq 4 (t-1),g.2.2 4 (by decide) (by decide)] at h₅
  rw [mult_eq 4 t] at h₆
  have h₉ := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 (2*t-1)))
  rw [mult_eq 2 (2*t-1)] at h₉
  have h₁₀ := (Nat.prime_three.dvd_mul.mp h₉).resolve_right (by omega)
  by_contra! h
  rcases (show mult 4 t=12 ∨ mult 4 t=24 ∨ mult 4 t=30 by omega) with h|h|h
  · exact fourth_middle (by omega) g.2.1 hb (g.2.2 2 (by decide) (by decide)) (.inr h)
      (g.2.2 4 (by decide) (by decide))
  · rw [h] at h₅ h₆
    rcases (show mult 2 (2*t-1)≤6 ∨ 9≤ mult 2 (2*t-1) by omega) with h|h <;>
      have := Nat.mul_le_mul_right (a (2*t-1)) h <;> rw [←mult_eq] at this <;> omega
  rw [h] at h₅ h₆
  rcases (show mult 2 (2*t-1)≤9 ∨ 12≤ mult 2 (2*t-1) by omega) with h|h <;>
    have := Nat.mul_le_mul_right (a (2*t-1)) h <;> rw [←mult_eq] at this <;> omega


theorem no_hundred (g : Grid t 9) (hh : mult 9 t=100)
    (hl : m < 5*t) (hu : 9*t<2*m) (_he : mult 2 m=2)
    (hw : 4*a (m-1)≤3*a m) : False := by
  have h₀ := low_grid_twin g (by omega) hl hu _he hw
  have h₁ := raw_double (m:=4*t) (n:=9*t) (by have := g.1;norm_num at *;omega) (by omega)
  rw [mult_eq 4 t,mult_eq 9 t,hh,←mul_assoc] at h₁
  have h₂ := Nat.lt_of_mul_lt_mul_right h₁
  have h₃ := twin_four g h₀ (by omega)
  have h₄ := (g.short (by decide : 4≤9)).lt (by decide : 3<4)
  have h₅ := (g.short (by decide : 3≤9)).dvd (by decide)
  rw [show a 3=4 by decide] at h₅
  have h₆ := g.transfer (by decide : 3∣9)
  rw [hh] at h₆
  have h₇ := mult_lower g.2.1.pos 3
  have h₈ := g.transfer (by decide : 3∣9)
  have h₉ : mult 3 t=4 := by
    rcases (show mult 3 t=4 ∨ mult 3 t=8 ∨ mult 3 t=12 ∨ mult 3 t=16 by omega)
      with h|h|h|h <;> rw [h] at h₆ <;> omega
  have h₁₀ := (show 128≤2^128 by decide).trans g.1
  have h₁₁ := OMA.A211384.prime_increment t (by omega) g.2.1
  have h₁₂ := increasing (show 3*(t-1)<3*t-1 by omega)
  have h₁₃ := increasing (show 3*t-1<3*t by omega)
  have h₁₄ := increasing (show 9*(t-1)<3*(3*t-1) by omega)
  have h₁₅ := increasing (show 3*(3*t-1)<9*t by omega)
  have h₁₆ : t-1≤a (t-1) := increasing.id_le _
  rw [mult_eq 3 (t-1),g.2.2 3 (by decide) (by decide),h₉] at h₁₂
  rw [mult_eq 3 t,h₉] at h₁₃
  rw [mult_eq 9 (t-1),g.2.2 9 (by decide) (by decide),hh] at h₁₄
  rw [mult_eq 9 t,hh] at h₁₅
  have h₁₇ : mult 3 (3*t-1)=25 := by
    by_contra! h
    rcases (show mult 3 (3*t-1) ≤ 24 ∨ 26 ≤ mult 3 (3*t-1) by omega)
      with h|h <;> have := Nat.mul_le_mul_right (a (3*t-1)) h <;> rw [←mult_eq] at this <;> omega
  have h₁₈ := (show 4∣a 3 by decide).trans (term_dvd (dvd_mul_right 3 (3*t-1)))
  rw [mult_eq 3 (3*t-1),h₁₇] at h₁₈
  omega

end A211384Short
#print axioms A211384Short.no_hundred
#print axioms A211384Short.twin_pair
#print axioms A211384Short.twin_four
