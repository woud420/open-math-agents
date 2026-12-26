import A211384Track22RecoverMarkDensity

/-!
# A bound on the logarithmic height of all three intervals from one doubling quotient
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.single_cap (h : FirstTie n z x y) (hz : 6630 ≤ z) :
    TriplingCap z (Q 2 z) := by
  have hn := h.floor
  have hd := h.lower (by decide : 2 ≤ 2) (by decide : 2 < 1473)
    (by omega : 3*1473 ≤ z) (by omega)
  have hh := double_record
  refine ⟨by omega,by omega,?_⟩
  intro d hp hl
  by_cases hg : 2 < d
  · exact Nat.le_of_succ_le (h.lower (by decide) hg (by omega) (by omega))
  rcases (show d=1 ∨ d=2 by omega) with rfl|rfl
  · rw [show Q 2 1=3 by decide];omega
  rw [show Q 2 2=2 by decide];omega

theorem mark_height_calc {A B U K : ℕ} (ha : A ≤ 2*U*(B*U^(3*(K-1))))
    (hb : B ≤ 2^K) (hu : U ≤ (2^K)^2) (hk : 1 ≤ K) :
    Nat.log 2 A+1 ≤ 10*K^2 := by
  have hh := ha.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hu)
    (Nat.mul_le_mul hb (Nat.pow_le_pow_left hu _)))
  rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_succ',←Nat.pow_add] at hh
  have := Nat.log_mono_right (b:=2) hh
  rw [Nat.log_pow (by decide)] at this
  rw [Nat.succ_eq_add_one] at this
  nlinarith only [this, hk, show K - 1 + 1 = K by omega]

theorem SlowLoss.height (h : SlowLoss n z q) (hu : Q 2 z ≤ z^2) :
    Nat.log 2 (a (3*z))+1 ≤ 10*(Nat.log 2 z+1)^2 := by
  have hs := h.first.slow_middle h.prime (by have := h.high;omega) h.wide h.drop
  have hh := (h.first.single_cap h.high).total (le_refl _)
  have he := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) z).le
  rw [←quot 2 z,←Nat.mul_assoc] at hs
  exact mark_height_calc (hs.le.trans (Nat.mul_le_mul_left _
    (show a z ≤ z*Q 2 z^(3*(Nat.log 2 z+1-1)) by simpa using hh))) he
    (hu.trans (Nat.pow_le_pow_left he _)) (by omega)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.single_cap
#print axioms A211384Rounding.LastFall.mark_height_calc
#print axioms A211384Rounding.LastFall.SlowLoss.height
