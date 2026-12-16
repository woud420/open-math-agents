import A211384DilationCheckSweep

/-!
# Four divisibilities without an alignment condition
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {x y t z P : ℕ}

theorem rectangle_move {u v : ℕ} (hu : 2≤u) (hv : 0<v)
    (h : P*a (u*v) ≤ a u*a v) (hj : incrementAt u≤P) :
    P*a ((u-1)*v) ≤ a (u-1)*a v ∧
    (incrementAt u<P → P*a ((u-1)*v)<a (u-1)*a v) := by
  have h₀ := increasing (Nat.mul_lt_mul_of_pos_right (show u-1<u by omega) hv)
  have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₀) (Nat.dvd_sub
    (term_dvd (dvd_mul_left v u)) (term_dvd (dvd_mul_left v (u-1))))
  have h₂ := (Nat.mul_le_mul_left P
    (show a ((u-1)*v) + a v ≤ a (u*v) by omega)).trans h
  rw [mul_add] at h₂
  have h₃ : a (u-1)+incrementAt u=a u := by
    unfold incrementAt
    exact Nat.add_sub_of_le (increasing (show u-1<u by omega)).le
  rw [←h₃,add_mul] at h₂
  exact ⟨by have := Nat.mul_le_mul_right (a v) hj;omega,
    fun hh => by have := Nat.mul_lt_mul_of_pos_right hh (pos _ hv);omega⟩

theorem gcd_of_rectangle (ht : 0<t) (hz : 0<z) :
    (P*a (t*z) ≤ a t*a z → P ≤ (a t).gcd (a z)) ∧
    (P*a (t*z) < a t*a z → P < (a t).gcd (a z)) := by
  have h₀ := Nat.lcm_dvd (term_dvd (dvd_mul_right t z)) (term_dvd (dvd_mul_left z t))
  have h₁ := Nat.mul_le_mul_left P (Nat.le_of_dvd (pos _ (Nat.mul_pos ht hz)) h₀)
  rw [← Nat.gcd_mul_lcm (a t) (a z)]
  have h₂ : 0 < (a t).lcm (a z) := Nat.lcm_pos (pos _ ht) (pos _ hz)
  exact ⟨fun h => Nat.le_of_mul_le_mul_right (h₁.trans h) h₂,
    fun h => Nat.lt_of_mul_lt_mul_right (h₁.trans_lt h)⟩

theorem LightPair.rectangle_gcd (h : LightPair x y) (ho : y≤x) (hg : 1 < incrementAt y) :
    let P := incrementAt x*incrementAt y
    P ≤ (a x).gcd (a y) ∧ P < (a (x-1)).gcd (a y) ∧
      P < (a x).gcd (a (y-1)) ∧ P < (a (x-1)).gcd (a (y-1)) := by
  intro P
  have hx := h.left
  have hy := h.right
  have h₀ : 0<x := by omega
  have h₁ : 0<y := by omega
  have h₂ := incrementAt_pos h₀
  have h₃ : incrementAt x<P := by
    simpa [P] using Nat.mul_lt_mul_of_pos_left hg h₂
  have h₅ := (rectangle_move hx h₁ h.small h₃.le).2 h₃
  have h₆ : P*a (x*(y-1)) < a x*a (y-1) := by
    have h₇ := fast_prior (show 0<x-1 by omega) (by omega) (show y-1<y by omega)
      hy ho le_rfl h.jump h.small
    rw [mul_comm x,mult_eq (y-1) x,←mul_assoc,mul_comm P,mul_comm (a x)]
    exact Nat.mul_lt_mul_of_pos_right h₇ (pos _ h₀)
  have h₇ := (rectangle_move hx (show 0<y-1 by omega) h₆.le h₃.le).2 h₃
  exact ⟨(gcd_of_rectangle h₀ h₁).1 h.small,
    (gcd_of_rectangle (by omega) h₁).2 h₅,
    (gcd_of_rectangle h₀ (by omega)).2 h₆,
    (gcd_of_rectangle (by omega) (by omega)).2 h₇⟩

end A211384Global
#print axioms A211384Global.LightPair.rectangle_gcd
