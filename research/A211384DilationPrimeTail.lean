import A211384DilationPrimeBand

/-!
# A large prime power in either term forbids primes near the smaller index
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {x y i z c q j : ℕ}

theorem LightPair.tail_power (h : LightPair x y) (ho : y≤x)
    (hi : 0 < i) (ht : i < y) (hg : 1 < incrementAt y)
    (hz : z=x ∨ z=x-1) (hq : q.Prime) (ha : a z=q^j*c)
    (hl : c*a y ≤ incrementAt x*incrementAt y*a i) : q∣a i := by
  have h₀ := h.column_bound ho hi ht hg hz
  let g := (a z).gcd (a i)
  let P := incrementAt x*incrementAt y
  have hp : 1<P := h.jump
  have h₁ : 0<g := Nat.gcd_pos_of_pos_right _ (pos _ hi)
  have h₂ : c<g := by
    by_contra! hh
    have h₃ := (Nat.mul_le_mul_left (a y) hh).trans
      (by rw [mul_comm (a y)];exact hl : a y*c≤P*a i)
    have h₄ : 0<P*(y-i+1)*g := by positivity
    change P*a i + P*(y-i+1)*g ≤ a y*g at h₀
    omega
  by_contra he
  have h₃ : ¬q∣g := fun hh => he (hh.trans (Nat.gcd_dvd_right ..))
  have h₄ : g ∣ q^j*c := ha ▸ Nat.gcd_dvd_left _ _
  have h₅ := ((hq.coprime_iff_not_dvd.mpr h₃).symm.pow_right j).dvd_of_dvd_mul_left h₄
  have h₆ := h.left
  have h₇ : 0<c := Nat.pos_of_mul_pos_left (show 0<q^j*c by rw [←ha];exact pos _ (by omega))
  exact h₂.not_ge (Nat.le_of_dvd h₇ h₅)

theorem LightPair.tail_composite (h : LightPair x y) (ho : y≤x)
    (hi : 3 ≤ i) (ht : i < y) (hg : 1 < incrementAt y)
    (hz : z=x ∨ z=x-1) (hq : q.Prime) (ha : a z=q^j*c)
    (hl : c*a y ≤ incrementAt x*incrementAt y*a (i-1)) :
    q ∣ incrementAt i ∧ ¬i.Prime := by
  have h₀ : q∣a (i-1) := h.tail_power ho (by omega) (by omega) hg hz hq ha hl
  have h₁ : q∣a i := h.tail_power ho (by omega) ht hg hz hq ha
    (hl.trans (Nat.mul_le_mul_left _ (increasing.monotone (by omega))))
  refine ⟨Nat.dvd_sub h₁ h₀,fun hh => hq.not_dvd_one ?_⟩
  have h₂ := Nat.dvd_sub h₁ h₀
  rwa [OMA.A211384.prime_increment i hi hh,Nat.add_sub_cancel_left] at h₂

theorem LightPair.prime_growth (h : LightPair x y) (ho : y≤x)
    (hi : 3 ≤ i) (ht : i < y) (hg : 1 < incrementAt y)
    (hz : z=x ∨ z=x-1) (hq : q.Prime) (ha : a z=q^j*c)
    (hp : i.Prime) :
    incrementAt x*incrementAt y*a (i-1) < c*a y := by
  exact lt_of_not_ge fun h' => (h.tail_composite ho hi ht hg hz hq ha h').2 hp

end A211384Global
#print axioms A211384Global.LightPair.tail_composite
#print axioms A211384Global.LightPair.prime_growth
