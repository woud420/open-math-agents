import A211384ShortTen
import A211384APThreeGrowth

/-!
# An excluded fourth quotient in the second class modulo three
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {u t n : ℕ}

/-- If the fourth row has width twelve, the middle of the second
row must be an odd multiple of three. -/
theorem twelve_middle (g : Grid u 4) (h : mult 4 u=12) :
    mult 2 u=6 ∧ a (2*u-1)=6*a (u-1)+3 ∧ u%3=1 := by
  have h₀ := (show 128≤2^128 by decide).trans g.1
  have h₁ := (g.short (by decide : 3≤4)).dvd (by decide)
  rw [show a 3=4 by decide] at h₁
  have h₂ := g.lt (by decide : 3<4)
  have h₃ := (g.short (by decide : 3≤4)).lt (by decide : 2<3)
  have h₄ := prime_multiple g.2.1 (by omega)
  have h₅ := mult_lower g.2.1.pos 2
  have h₆ : mult 2 u ≠ 3 :=
    fun hh => fourth_middle (by omega) g.2.1 hh (g.2.2 2 (by decide) (by decide)) (.inr h)
      (g.2.2 4 (by decide) le_rfl)
  have h₇ : mult 2 u=6 := by omega
  have h₈ := increasing (show 2*(u-1)<2*u-1 by omega)
  have h₉ := increasing (show 2*u-1<2*u by omega)
  have ha := increasing (show 2*(2*u-1)<4*u by omega)
  rw [mult_eq 2 (u-1),g.2.2 2 (by decide) (by decide),h₇] at h₈
  rw [mult_eq 2 u,h₇,OMA.A211384.prime_increment u (by omega) g.2.1] at h₉
  rw [mult_eq 4 u,h,OMA.A211384.prime_increment u (by omega) g.2.1] at ha
  have hb : u-1≤a (u-1) := increasing.id_le _
  have hc := mult_lower (show 0<2*u-1 by omega) 2
  have hd : mult 2 (2*u-1)=2 := by
    by_contra! hh
    have := Nat.mul_le_mul_right (a (2*u-1)) (show 3 ≤ mult 2 (2*u-1) by omega)
    rw [←mult_eq] at this
    omega
  have he := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right 2 (2*u-1)))
  rw [mult_eq 2 (2*u-1),hd] at he
  refine ⟨h₇,by omega,?_⟩
  have hf : ¬3∣u := fun hh => ((Nat.dvd_prime g.2.1).mp hh).elim (by omega) (by omega)
  by_contra! hh
  have := (show 4∣a 3 by decide).trans (term_dvd (show 3∣2*u-1 by omega))
  omega

theorem fourth_second (g : Grid u 4) (hr : u%3=2) : 18 ≤ mult 4 u := by
  have h₁ := g.dvd (by decide)
  rw [show a 4=6 by decide] at h₁
  have h₂ := grid_four u g
  by_contra! h
  have := (twelve_middle g (by omega)).2.2
  omega

end A211384Short
#print axioms A211384Short.twelve_middle
#print axioms A211384Short.fourth_second
