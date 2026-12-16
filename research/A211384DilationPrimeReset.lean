import A211384DilationTwinPower
import A211384ProngClimb

/-!
# A prime two places back forces the full modulus at the intervening index
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {x y z i q j c : ℕ}

theorem LightPair.coprime_row (h : LightPair x y) (ho : y≤x)
    (hi : 0 < i) (ht : i < y) (hg : 1 < incrementAt y)
    (hz : z=x ∨ z=x-1) (hq : q.Prime) (ha : a z=q^j*c) (hc : 0<c)
    (hh : ¬q∣a i) :
    let P := incrementAt x*incrementAt y
    P*a i + P*(y-i+1)*c ≤ a y*c := by
  intro P
  have h₀ := h.column_bound ho hi ht hg hz
  let g := (a z).gcd (a i)
  have hp : 1<P := h.jump
  have h₁ : 0<g := Nat.gcd_pos_of_pos_right _ (pos _ hi)
  have h₂ : ¬q∣g := fun h => hh (h.trans (Nat.gcd_dvd_right ..))
  have h₃ : g ∣ q^j*c := ha ▸ Nat.gcd_dvd_left _ _
  have h₄ := ((hq.coprime_iff_not_dvd.mpr h₂).symm.pow_right j).dvd_of_dvd_mul_left h₃
  have h₅ := Nat.le_of_dvd hc h₄
  change P*a i + P*(y-i+1)*g ≤ a y*g at h₀
  have h₆ := Nat.le_of_mul_le_mul_right
    ((Nat.le_add_left _ _).trans h₀ : P*(y-i+1)*g ≤ a y*g) h₁
  have h₇ := Nat.mul_le_mul_left (a y-P*(y-i+1)) h₅
  rw [Nat.sub_mul,Nat.sub_mul] at h₇
  have := Nat.mul_le_mul_right c h₆
  omega

theorem LightPair.prime_floor (h : LightPair x y) (ho : y≤x)
    (hi : 3 ≤ i) (ht : i < y) (hg : 1 < incrementAt y)
    (hz : z=x ∨ z=x-1) (hq : q.Prime) (ha : a z=q^j)
    (hp : i.Prime) :
    incrementAt x*incrementAt y*(a i+(y-i+1)) ≤ a y := by
  have h₀ : a z=q^j*1 := by rw [ha,mul_one]
  rw [mul_add]
  by_cases hh : q∣a i
  · have h₁ := OMA.A211384.prime_increment i hi hp
    have h₂ : ¬q∣a (i-1) := by
      intro h'
      have := Nat.dvd_sub hh h'
      rw [h₁,Nat.add_sub_cancel_left] at this
      exact hq.not_dvd_one this
    have h₃ := h.coprime_row ho (by omega) (by omega) hg hz hq h₀ (by decide) h₂
    simp only [mul_one] at h₃
    rw [←mul_add,show a (i-1)+(y-(i-1)+1)=a i+(y-i+1) by omega,mul_add] at h₃
    exact h₃
  simpa only [mul_one] using h.coprime_row ho (by omega) ht hg hz hq h₀ (by decide) hh

theorem LightPair.prime_reset (h : LightPair x y) (ho : y≤x)
    (hy : 9 ≤ y) (hg : 1 < incrementAt y)
    (hq : q.Prime) (ha : a x=q^j) (hp : (y-2).Prime) :
    let P := incrementAt x*incrementAt y
    a (y-1)=M (y-1) ∧ P*(a (y-2)+2) ≤ M (y-1) ∧
      ∀ r k : ℕ, r.Prime → y-1≠r^k := by
  intro P
  have h₀ := h.prime_floor ho (by omega) (by omega) hg (.inl rfl) hq ha hp
  have h₁ : incrementAt y≤P := Nat.le_mul_of_pos_left _ (incrementAt_pos (by omega))
  have h₂ : a (y-1)+incrementAt y=a y := Nat.add_sub_of_le (increasing (by omega)).le
  have h₃ : P*(a (y-2)+2) ≤ a (y-1) := by
    change P*(a (y-2)+(y-(y-2)+1)) ≤ a y at h₀
    rw [show a (y-2)+(y-(y-2)+1)=(a (y-2)+2)+1 by omega,mul_add,mul_one] at h₀
    omega
  have h₄ := (Nat.mul_le_mul_right _ (show 2≤P by omega)).trans h₃
  have h₅ := greedy (y-1) (by omega)
  rw [show y-1-1=y-2 by omega] at h₅
  have h₆ : 3*a (y-1-1)<2*a (y-1) := by rw [show y-1-1=y-2 by omega];omega
  have h₇ := (A211384Prong.low_multiplier (by omega) h₆).resolve_right (by omega)
  exact ⟨h₇,h₃.trans_eq h₇,A211384Prong.no_power (by omega) h₆⟩

end A211384Global
#print axioms A211384Global.LightPair.prime_floor
#print axioms A211384Global.LightPair.prime_reset
