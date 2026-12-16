import A211384GrowthTripleProducts

/-!
# Both doubling quotients constrain jumps at semiprimes
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}


theorem scaled_difference (he : ¬Decrease N) (hp : p.Prime) (hq : q.Prime)
    (hl : p*q<N) :
    mult 2 q*M (p*q) ≤ 4*a (p*q) := by
  have hb := Nat.le_of_dvd (Nat.mul_pos (pos _ hp.pos) (pos _ hq.pos))
    ((semi_upper hp hq).trans (Nat.lcm_dvd_mul ..))
  have h₀ := Nat.mul_le_mul_left (mult 2 q) hb
  by_cases hp₂ : p=2
  · subst p
    rw [show a 2=3 by decide,mul_left_comm,←mult_eq] at h₀
    omega
  by_cases hq₂ : q=2
  · subst q
    have hm := Nat.le_of_dvd (pos _ (Nat.mul_pos hp.pos hq.pos))
      (modulus_dvd (by have := hp.two_le;omega : 3≤p*2))
    rw [show mult 2 2=2 by decide]
    omega
  have h₁ : 3≤p := by have := hp.two_le;omega
  have h₂ := Nat.sub_lt hp.pos (by decide : 0<1)
  have h₃ := Nat.mul_lt_mul_of_pos_right h₂ hq.pos
  rw [mul_comm (p-1)] at h₃
  have h₄ := even_row he hq.pos (by have := hq.eq_two_or_odd.resolve_left hq₂;omega)
    (d:=p-1) (by omega) (by have := hp.eq_two_or_odd;omega) (h₃.trans hl)
  have h₅ := show 3*a p ≤ 4*a (p-1) by
    have := increasing.monotone (show 2≤p-1 by omega)
    rw [show a 2=3 by decide] at this
    rw [OMA.A211384.prime_increment p h₁ hp]
    omega
  have h₆ := Nat.mul_le_mul_left (mult 2 q * a q) h₅
  have h₇ := increasing h₃
  calc
    _ ≤ mult 2 q * (a p * a q) := h₀
    _ ≤ 4*a (p*q) := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0<3)
      rw [show 3*(mult 2 q*(a p*a q))=mult 2 q*a q*(3*a p) by ring]
      refine h₆.trans ?_
      rw [show mult 2 q*a q*(4*a (p-1))=4*(mult 2 q*(a q*a (p-1))) by ring]
      omega

theorem semiprime_jump (he : ¬Decrease N) (hp : p.Prime) (hq : q.Prime)
    (hl : p*q<N) :
    mult 2 q*(a (p*q)-a (p*q-1)) ≤ 4*a (p*q) := by
  have h := Nat.mul_le_mul hp.two_le hq.two_le
  exact (Nat.mul_le_mul_left _ (greedy _ (by omega))).trans (scaled_difference he hp hq hl)

theorem smooth (he : ¬Decrease N) (hp : p.Prime) (hq : q.Prime) (hq₀ : 500≤q)
    (hl : p*q<N) :
    127*a (p*q) ≤ 128*a (p*q-1) := by
  have h₀ := double_floor (small he) hq₀ ((Nat.mul_le_mul_right _ hp.two_le).trans_lt hl)
  have h₁ := Nat.mul_le_mul_right (a (p*q)-a (p*q-1)) h₀
  have h₂ := semiprime_jump he hp hq hl
  omega

end A211384GrowthTriple
#print axioms A211384GrowthTriple.scaled_difference
#print axioms A211384GrowthTriple.semiprime_jump
#print axioms A211384GrowthTriple.smooth
