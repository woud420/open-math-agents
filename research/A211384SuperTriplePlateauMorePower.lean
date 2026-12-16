import A211384SuperTriplePlateauMoreMeet

/-!
# A strict gain in the exponent between the square and cubic scales
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}

variable {D z u : ℕ}

theorem align :
    ∀ᶠ m : ℕ in atTop, ∀ p d : ℕ, p ≤ 6*m/5+1 → d^4 ≤ m → 0 < d →
      ∃ t z : ℕ, t.Prime ∧ 3 ≤ t ∧ m ≤ t^2 ∧ t ≤ z ∧ d ∣ z ∧
      (t^2*(t+1))^2 ≤ 4*m^3 ∧ (p*z)^2 ≤ 4*m^3 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (prime_cell (by decide : 0 < 11))
  filter_upwards [eventually_ge_atTop ((10*(N+100))^2)] with m hm
  intro p d hp hd hd₀
  let s := Nat.sqrt m
  let b := s/10
  have hb : N+100 ≤ b := (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr (by
    rw [mul_comm]; exact Nat.le_sqrt.mpr (by rwa [←sq]))
  have hl : (10*b)^2 ≤ m := by
    rw [sq]
    exact Nat.le_sqrt.mp (show 10*b ≤ s from Nat.mul_div_le ..)
  have hu : m ≤ (10*b+10)^2 := by
    by_contra! h
    have : 10*b+10 ≤ s := Nat.le_sqrt.mpr (by rw [← sq]; exact h.le)
    unfold b at this
    omega
  obtain ⟨t,ht,ht₁,ht₂⟩ := hN b (by omega)
  have hh : d ≤ b := by
    by_contra! h
    have : (d^2)^2 ≤ (10*b+10)^2 := by rw [←pow_mul];exact hd.trans hu
    have hx : d^2 ≤ 10*b+10 := le_of_not_gt fun h =>
      this.not_gt (Nat.pow_lt_pow_left h (by decide))
    nlinarith
  let z := d*(t/d+1)
  have hz : z ≤ 13*b := by
    unfold z
    rw [mul_add,mul_one]
    have := Nat.mul_div_le t d
    omega
  refine ⟨t,z,ht,by omega,hu.trans (Nat.pow_le_pow_left (by omega) _),
    (Nat.lt_mul_div_succ _ hd₀).le,dvd_mul_right ..,?_,?_⟩
  · have h₁ := Nat.mul_le_mul (Nat.pow_le_pow_left ht₂ 2) (show t+1 ≤ 13*b by omega)
    nlinarith only [Nat.pow_le_pow_left h₁ 2, Nat.pow_le_pow_left hl 3,
      show 0 ≤ b^6 by positivity]
  have : 20 ≤ m := by nlinarith
  have h₁ : 4*p ≤ 5*m := by omega
  have h₂ := Nat.pow_le_pow_left (Nat.mul_le_mul h₁ hz) 2
  have h₃ := Nat.mul_le_mul_left (m^2) hl
  nlinarith only [h₂,h₃,show 0 ≤ m^3 by positivity]

theorem short_factor :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ m : ℕ in atTop, ∀ y : ℕ, 4*m^3 ≤ y^2 → y ≤ 2*m^2 →
      ∃ u : ℕ, u^(3*D+1) ≤ y^(3*D) ∧ a m^5 < a y^3 * a u := by
  obtain ⟨D,hD,h⟩ := Shift.choose_shift
  refine ⟨D,hD,?_⟩
  filter_upwards [h,align,eventually_ge_atTop 3] with m hm ha hl
  intro y hy hy₀
  obtain ⟨p,d,hp,hp₁,hp₂,hd,hd₁,hd₂,hdiv⟩ := hm
  obtain ⟨t,z,ht,ht₁,ht₂,hz,⟨v,hv⟩,h₁,h₂⟩ :=
    ha p d (by omega) hd₂ hd.pos
  have hx : p*z ≤ y := le_of_not_gt fun h =>
    (h₂.trans hy).not_gt (Nat.pow_lt_pow_left h (by decide))
  have hw : t^2*(t+1) ≤ y := le_of_not_gt fun h =>
    (h₁.trans hy).not_gt (Nat.pow_lt_pow_left h (by decide))
  let u := (p-1)*v
  have hv₀ : 0 < v := by
    have := ht.pos.trans_le hz
    rw [hv] at this
    exact Nat.pos_of_mul_pos_left this
  have hu : d*u ≤ y := by
    have : (p-1)*z ≤ y := (Nat.mul_le_mul_right _ (Nat.sub_le ..)).trans hx
    rw [hv, mul_left_comm] at this
    exact this
  refine ⟨u,?_,double_bound ht ht₁ hp (by omega) hp₁ hz
    (Nat.mul_pos (by omega : 0 < p-1) hv₀) (dvd_mul_right ..)
    (by rw [hv];exact Nat.mul_dvd_mul_right hdiv _) hx ht₂ hw⟩
  have hd₃ : y ≤ d^(3*D) := by
    rw [mul_comm 3 D, pow_mul]
    apply hy₀.trans
    exact (show 2*m^2 ≤ m^3 by nlinarith).trans (Nat.pow_le_pow_left hd₁ _)
  have hu₁ := (Nat.le_mul_of_pos_left u hd.pos).trans hu
  rw [pow_succ']
  exact (Nat.mul_le_mul_right _ (hu₁.trans hd₃)).trans
    (by rw [←mul_pow]; exact Nat.pow_le_pow_left hu _)

end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.short_factor
