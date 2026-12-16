import A211384Low18Short
import A211384Edge18Semi
import A211384MidRatio

/-!
# Excluding every odd semiprime factor through 127 at the first low quotient
-/
namespace A211384Low18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k H i : ℕ}


private theorem prime_cut (hp : p.Prime) (hl : 83<p) (hu : p<127) :
    9*a p ≤ 614656 := by
  rw [←table_eq p (by omega) (by omega)]
  exact (by decide +kernel : ∀ i : Fin 127, 83< i.val → i.val.Prime →
    9*table5 i.val ≤ 614656) ⟨p,by omega⟩ hl hp

theorem no_excess_three (hl : FirstLow (p*q)) (hp : p.Prime) (hq : q.Prime)
    (hp' : 3≤p) (hq' : 3≤q) : ¬27∣a (2*p) := by
  intro h
  have hh := hl.large
  have h₀ : ¬3∣M (p*q) := by
    intro h₀
    exact (Nat.prime_three.dvd_mul.mp ((h₀.trans (semi_upper hp hq)).trans
      (Nat.lcm_dvd_mul ..))).elim (three_not_prime_term hp hp') (three_not_prime_term hq hq')
  obtain ⟨R,hR,hR',ha⟩ := A211384Edge18.first_multiplier hl
  have h₁ := h.trans (term_dvd (show 2*p ∣ 2*(p*q) from Nat.mul_dvd_mul_left _ (dvd_mul_right ..)))
  rw [mult_eq 2 (p*q),ha,←mul_assoc] at h₁
  have h₂ : 27 ∣ mult 2 (p*q)*R :=
    ((Nat.prime_three.coprime_iff_not_dvd.mpr h₀).pow_left 3).dvd_of_dvd_mul_right h₁
  have h₃ := Nat.le_of_dvd (Nat.mul_pos
    ((by decide : 0<2).trans_le (mult_lower (by omega : 0<p*q) 2)) hR) h₂
  have := Nat.mul_le_mul hl.2.1 hR'
  omega

theorem semi127 (h : A211384Six18.window 0 15000) (hl : FirstLow (p*q))
    (hp : p.Prime) (hq : q.Prime) (hh : 3≤p) (he : ¬Earlier (2*(p*q))) : 127<p := by
  have hx := A211384Edge18.semi83 h hl hp hq hh he
  by_contra! hu
  have hh₀ := hl.large
  have hq₀ : 600≤q := by have := Nat.mul_le_mul_right q hu;omega
  rcases hu.eq_or_lt with rfl|hu'
  · apply no_excess_three hl hp hq hh (by omega)
    rw [←table_eq (2*127) (by decide) (by decide)]
    decide +kernel
  have hp₀ : 85≤p := by
    by_contra! h'
    rw [show p=84 by omega] at hp
    exact (by decide : ¬ Nat.Prime 84) hp
  have hy := (semi_upper hp hq).trans (Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..))
  have hz := Nat.le_of_dvd (Nat.mul_pos (pos _ hp.pos) (pos _ hq.pos)) hy
  have ha := (three_jump hl.1 hl.2.1 hl.prev).2.2.trans (Nat.mul_le_mul_left 9 hz)
  have hb := Nat.mul_le_mul_right (a q) (prime_cut hp hx hu')
  rw [mul_assoc] at hb
  have hc := short_four h hq₀ hl (Nat.mul_le_mul_right q hp₀)
  exact hc.not_ge (ha.trans hb)

end A211384Low18
#print axioms A211384Low18.no_excess_three
#print axioms A211384Low18.semi127
