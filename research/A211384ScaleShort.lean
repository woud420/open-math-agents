import A211384ScaleRecurrence
import A211384ShiftMargin

/-!
# Changing quotients across a short interval force a large scaled increase
-/
namespace A211384Scale
open Filter OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2000

theorem price {b e k : ℕ} (hb : 0<b) (he : b<e) (hk : 0<k)
    (hd : mult k e < mult k b) :
    a b*a e < a (k*e)*(a e-a b) := by
  have hg := increasing he
  have h₀ := increasing (Nat.mul_lt_mul_of_pos_left he hk)
  rw [mult_eq k b,mult_eq k e] at h₀
  have h₁ := (Nat.mul_le_mul_right (a b) (show mult k e+1 ≤ mult k b from hd)).trans_lt h₀
  rw [add_mul,one_mul] at h₁
  have h₂ : a b < mult k e*(a e-a b) := by rw [Nat.mul_sub];omega
  rw [mult_eq k e,mul_right_comm]
  exact Nat.mul_lt_mul_of_pos_right h₂ (pos e (by omega))

theorem signed_change {b e k : ℕ} (hb : 0<b) (he : b<e) (hk : 0<k)
    (hs : a (k*e)≤a (k*b)+a e) (hd : mult k b≠mult k e) :
    mult k e < mult k b := by
  rcases lt_or_gt_of_ne hd with h|h
  · have h₀ := Nat.mul_lt_mul_of_pos_left (increasing he) (hk.trans_le (mult_lower hb k))
    have h₁ := Nat.mul_le_mul_right (a e) (show mult k b+1 ≤ mult k e from h)
    rw [add_mul,one_mul] at h₁
    rw [mult_eq k e,mult_eq k b] at hs
    omega
  exact h

/-- Bounds at both ends, using two extra powers of the scale factor in the estimate. -/
theorem ends (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q c : ℕ, q^401≤p → p-1=q*c →
      a (c*(p+1))-a (c*p)≤p^D*a p →
      (p^D*a p)^2<a (c*p) ∧ (p^D*a p)^2<a (c*(p+1)) := by
  filter_upwards [A211384Shift.sharp_window (D+1),eventually_ge_atTop 3]
    with p h hp q c hq hc hs
  have h₀ : 0<a p := pos _ (by omega)
  let z := p^D*a p
  have hz : 0<z := Nat.mul_pos (pow_pos (by omega) _) h₀
  have h₁ : 2*z≤p^(D+1)*a p := by
    rw [pow_succ',mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₂ := (h q c hq hc).resolve_right (by unfold z at *;omega)
  have h₃ := (Nat.pow_le_pow_left h₁ 2).trans_lt h₂
  rw [mul_pow] at h₃
  have h₄ : z≤z^2 := Nat.le_self_pow (by decide) _
  change a _-a _≤z at hs
  change z^2<_ ∧ z^2<_
  omega

end A211384Scale
#print axioms A211384Scale.price
#print axioms A211384Scale.signed_change
#print axioms A211384Scale.ends
