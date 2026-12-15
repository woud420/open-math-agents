import A211384ScaleLocal

/-!
# Every short block has a drop unless the lower sequence starts high
-/
namespace A211384Scale
open Filter OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2000

theorem end_limit {b e q r : ℕ} (hb : 0<b) (he : b≤e) (hq : 0<q)
    (hs : a (q*e)≤a (q*b)+a b) (hd : mult q b < mult q e+r) :
    a e ≤ (r+1)*a b := by
  have h₁ := hb.trans_le he
  have h₂ := hq.trans_le (mult_lower h₁ q)
  have h₃ := Nat.le_mul_of_pos_right r h₂
  apply Nat.le_of_mul_le_mul_left _ h₂
  rw [←mult_eq,←mul_assoc,mul_comm (mult q e),add_mul,one_mul]
  rw [mult_eq q b,←Nat.succ_mul] at hs
  exact hs.trans (Nat.mul_le_mul_right _ (by omega))

theorem window_decline (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ Q q b e W : ℕ, 0<Q → Q^1601≤p → 0<q →
      2≤b → e<p^2 → p^2≤Q*(b+1) → p≤2*Q*W →
      a (q*e)≤a (q*b)+p^D*a p → a e≤(p^D*a p)^2 →
      ∀ j, b+W≤j → j≤e → mult q j < mult q (j-W) := by
  filter_upwards [A211384Shift.polynomial_interval D,eventually_ge_atTop 3]
    with p h hp Q q b e W hQ hq hk hb he hl hw hs hy j hj hj'
  have hw' : 0<W := Nat.pos_of_mul_pos_left (show 0<2*Q*W by omega)
  have h₀ := (h Q j W hQ hq (hl.trans (Nat.mul_le_mul_left _ (by omega)))
    (by omega) hw).resolve_left (not_lt.mpr ((increasing.monotone hj').trans hy))
  have h₁ := increasing.monotone (Nat.mul_le_mul_left q (show b≤j-W by omega))
  have h₂ := increasing.monotone (Nat.mul_le_mul_left q hj')
  exact strict_fall (by omega) (by omega) hk (by omega)

end A211384Scale
#print axioms A211384Scale.end_limit
#print axioms A211384Scale.window_decline
