import A211384Track22RecoverCostSemi

/-!
# The entire earlier prefix is bounded if the selected jump uses only two primes
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.cost_cap (h : FirstTie n z x y) (hj : RestJump z t i)
    (hl : 2*t ≤ 3*z) (hh : LiftProduct i) (hb : 10 ≤ b) (ht : 3*(b+2) ≤ 2*t) :
    TriplingCap b (72*(t-z)) := by
  have hv := (h.cost_endpoint hj hl hh).2
  have hx := hj.left
  have hy := hj.right
  have hn := h.floor
  refine ⟨hb,by omega,?_⟩
  intro d hd he
  by_cases ho : 2 < d
  · have hh' := h.lower (by decide : 2 ≤ 2) ho (by omega : 3*d ≤ t/2) (by omega)
    omega
  rcases (show d=1 ∨ d=2 by omega) with rfl|rfl
  · rw [show Q 2 1=3 by decide]
    omega
  rw [show Q 2 2=2 by decide]
  omega

theorem FirstTie.cost_full (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6630 ≤ z) (hu : 2*z ≤ q) (hd : Q 2 (3*q) < Q 2 z)
    (ht : 2*((2*z+2)/3) ≤ t) (hl : 2*t ≤ 3*z)
    (hj : RestJump z t i) (hh : LiftProduct i) :
    a t < 72*(t-z)*a z ∧
    a z < 2*(((2*z+2)/3)*(72*(t-z))^(3*Nat.log 2 ((2*z+2)/3))) := by
  have ha := h.slow_base hp (by omega) (by omega) hd
  have hb := h.cost_cap hj hl hh (by omega : 10 ≤ (2*z+2)/3) (by omega)
  have he := hb.total (Nat.le_refl _)
  have hx := hj.right
  exact ⟨(h.cost_endpoint hj hl hh).1.trans_le
    (Nat.mul_le_mul_left _ (term_mono (by omega : i/2 ≤ z))),by omega⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.cost_cap
#print axioms A211384Rounding.LastFall.FirstTie.cost_full
