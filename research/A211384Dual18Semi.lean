import A211384Dual18Finish

/-!
# Odd semiprimes at the first low index

The multiplier test excludes every small prime except three up to
seventy-one. Then two successive applications at dilations thirteen
and ten or thirteen and thirteen handle the next two intervals.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}


private theorem charges (hp : p.Prime) (hl : 5≤p) (hu : p≤71) :
    (9*a p)^5 < p^13 := by
  rw [←table_eq p (by omega) (by omega)]
  exact (by decide +kernel : ∀ i : Fin 72, 5≤ i.val → i.val.Prime →
    (9*table5 i.val)^5 < i.val^13) ⟨p,by omega⟩ hl hp

private theorem second_interval (hp : p.Prime) (hl : 71<p) (hu : p≤83) :
    9*a p ≤ 172480 := by
  rw [←table_eq p (by omega) (by omega)]
  exact (by decide +kernel : ∀ i : Fin 84, 71< i.val → i.val.Prime →
    9*table5 i.val ≤ 172480) ⟨p,by omega⟩ hl hp

private theorem last_interval (hp : p.Prime) (hl : 83<p) (hu : p<127) :
    9*a p ≤ 614656 := by
  rw [←table_eq p (by omega) (by omega)]
  exact (by decide +kernel : ∀ i : Fin 127, 83< i.val → i.val.Prime →
    9*table5 i.val ≤ 614656) ⟨p,by omega⟩ hl hp

theorem first_semiprime (hl : FirstLow (p*q)) (hp : p.Prime) (hq : q.Prime) :
    127<p := by
  by_contra! hu
  have hd := hl.large
  have hq₁ : 600≤q := by have := Nat.mul_le_mul_right q hu;omega
  have hy := (semi_upper hp hq).trans (Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..))
  have hz := Nat.le_of_dvd (Nat.mul_pos (pos _ hp.pos) (pos _ hq.pos)) hy
  have ha := (three_jump hl.1 hl.2.1 hl.prev).2.2.trans (Nat.mul_le_mul_left 9 hz)
  rw [←mul_assoc 9] at ha
  have hp₁ := hp.two_le
  by_cases h₁ : p≤4
  · have ho : p=2 ∨ p=3 := by
      have : p≠4 := by intro h;rw [h] at hp;exact (by decide : ¬ Nat.Prime 4) hp
      omega
    rcases ho with rfl|rfl
    · rw [show a 2=3 by decide] at ha
      have := A211384Edge18.short_growth hq₁ (by omega) hl le_rfl
      omega
    rw [show a 3=4 by decide,show 2*(3*q)=6*q by omega] at ha
    have := first_sixth hl hq₁ (by omega)
    omega
  by_cases h₂ : p≤71
  · have hh := (power_two_targets hl hp.pos).1
    rw [mult_eq 2 (p*q),mult_eq p q,←mul_assoc] at ha
    exact (charges hp (by omega) h₂).not_ge (hh.trans
      (Nat.pow_le_pow_left (Nat.le_of_mul_le_mul_right ha (pos _ hq.pos)) _))
  have h₃ := Nat.mul_le_mul_right q (show 72≤p by omega)
  have hx := A211384Edge18.growth13 hl hq₁ (by omega)
  by_cases h₄ : p≤83
  · have hh := ha.trans (Nat.mul_le_mul_right _ (second_interval hp (by omega) h₄))
    have := (first_ten (m:=13*q) hl (by omega) (by omega)).trans_le
      (increasing.monotone (show 10*(13*q)≤2*(p*q) by omega))
    omega
  rcases hu.eq_or_lt with rfl|hu'
  · apply A211384Low18.no_excess_three hl hp hq (by omega) (by omega)
    rw [←table_eq (2*127) (by decide) (by decide)]
    decide +kernel
  have hp₀ : 85≤p := by
    have : p≠84 := by intro h;rw [h] at hp;exact (by decide : ¬ Nat.Prime 84) hp
    omega
  have := Nat.mul_le_mul_right q hp₀
  have hh := ha.trans (Nat.mul_le_mul_right _ (last_interval hp (by omega) hu'))
  have := (A211384Edge18.growth13 (m:=13*q) hl (by omega) (by omega)).trans_le
    (increasing.monotone (show 13*(13*q)≤2*(p*q) by omega))
  omega

end A211384Dual18
#print axioms A211384Dual18.first_semiprime
