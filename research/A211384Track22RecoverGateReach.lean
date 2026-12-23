import A211384Track22RecoverGateOrder

/-!
# Propagating rounded upper bounds through an entire interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def nextBound (n p i b : ℕ) : ℕ :=
  ((gate p (i-1) b*a (i-1)+interiorGain p i) /
    (K p i*(a (i-1)+fee n i))+1)*K p i

theorem nextBound_le (hp : 1 < p) (hi : 4 ≤ i) (hl : Q p (i-1) ≤ b)
    (he : ¬ Earlier n) : Q p i ≤ nextBound n p i b := by
  have ht := Nat.mul_le_mul_right (a (i-1)) (gate_lower hp (by omega) hl)
  rw [quot] at ht
  have hv : a (p*i-1) ≤ gate p (i-1) b*a (i-1)+interiorGain p i := by
    rw [interiorGain]
    omega
  have hx := fee_bound he (i-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hx
  have hg := Nat.mul_le_mul_left (K p i) hx
  have hd := Nat.mul_pos (pitch_pos hp (by omega : 0 < i))
    (show 0 < a (i-1)+fee n i by have := positive (show 0 < i-1 by omega);omega)
  rw [nextBound,quotient_formula hp (by omega)]
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add_right
  apply (Nat.le_div_iff_mul_le hd).mpr
  exact (Nat.mul_le_mul_left _ hg).trans ((Nat.div_mul_le_self ..).trans hv)

def route (n p x b : ℕ) : ℕ → ℕ
  | 0 => b
  | w+1 => nextBound n p (x+w+1) (route n p x b w)

theorem route_le (hp : 1 < p) (hx : 3 ≤ x) (hl : Q p x ≤ b)
    (he : ¬ Earlier n) (w : ℕ) : Q p (x+w) ≤ route n p x b w := by
  induction w with
  | zero => exact hl
  | succ w ih =>
    rw [route,←Nat.add_assoc]
    exact nextBound_le hp (by omega) (by rwa [Nat.add_sub_cancel]) he

theorem route_force (hp : 1 < p) (hx : 3 ≤ x) (hl : Q p x ≤ b)
    (hu : u ≤ Q p (x+w)) (hr : route n p x b w < u) : Earlier n := by
  by_contra he
  exact hr.not_ge (hu.trans (route_le hp hx hl he w))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.nextBound_le
#print axioms A211384Rounding.LastFall.route_le
#print axioms A211384Rounding.LastFall.route_force
