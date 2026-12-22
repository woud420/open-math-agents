import A211384Track22ActualFall
import A211384Track22FinitePowerProductDivisors

/-!
# Two fixed small rows before an exact square
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem small_rows (hp : p.Prime) (hl : 7 ≤ p) (hn : ¬ Earlier (p^2)) :
    a 4 ≤ Q 3 p ∨ a 7 ≤ Q 6 p := by
  have ht : 3*p < p^2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hp.pos
  have h₃ := (price_three hp hl ht hn).1
  have h₂ : 3 ≤ Q 2 p := Nat.le_of_mul_le_mul_right
    (by rw [quot]; exact two_low hp (by omega)) (positive hp.pos)
  have hs := quotient_strict hp.pos (show 2 < 3 by decide)
  have hv := divides (Nat.dvd_mul_right 2 p)
  rw [←quot 2 p,show a 2=3 by decide] at hv
  have hw := divides (orbit_even_pred (prime_iff.mpr hp) (by omega))
  rw [show a 2=3 by decide] at hw
  have ha := prime_step (prime_iff.mpr hp) (by omega)
  have hc := Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬ 3 ∣ a p by omega)
  have hr := hc.dvd_of_dvd_mul_right hv
  rw [show a 4=6 by decide,show a 7=13 by decide]
  by_cases hg : 6 ≤ Q 3 p
  · exact .inl hg
  have h₆ := q_pos (by decide : 0 < 6) hp.pos
  have h₁ := quotient_dvd hp.pos (by decide : 3 ∣ 6)
  have h₄ := quotient_dvd hp.pos (by decide : 2 ∣ 6)
  rw [show Q 3 p=5 by omega] at h₁
  rw [show Q 2 p=3 by omega] at h₄
  exact .inr (by omega)

theorem witness_row (hp : p.Prime) (hl : 7 ≤ p) (hn : ¬ Earlier (p^2)) :
    ∃ z, (z=4 ∨ z=7) ∧ a z ≤ Q (z-1) p := by
  rcases small_rows hp hl hn with h | h
  · exact ⟨4,.inl rfl,h⟩
  exact ⟨7,.inr rfl,h⟩

theorem crossing (hz : 1 < z) (ha : a z ≤ Q (z-1) p)
    (h₀ : 0 < x) (hu : x ≤ v*z) (hi : (z-1)*p < t*z) (ht : v*(t*z) ≤ x*p)
    (hx : a (x*p) ≤ a x * a p) : Q v (t*z) < Q v z := by
  have hs : a z*a p < a (t*z) := by
    have := Nat.mul_le_mul_right (a p) ha
    rw [quot] at this
    exact this.trans_lt (strict_index hi)
  have hv := Nat.pos_of_mul_pos_right (show 0 < v*z by omega)
  apply Nat.lt_of_mul_lt_mul_right (a:=a (t*z))
  rw [quot]
  refine ((term_mono ht).trans hx).trans_lt ?_
  refine (Nat.mul_le_mul_right _ (term_mono hu)).trans_lt ?_
  rw [←quot v z,Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left hs (q_pos hv (by omega))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.small_rows
#print axioms A211384Rounding.LastFall.witness_row
#print axioms A211384Rounding.LastFall.crossing
