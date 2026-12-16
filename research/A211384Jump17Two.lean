import A211384Jump17Short

/-!
# Shortened intervals at small prime pairs
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {N n p q x y k K r d l m : ℕ}

private theorem five_cancel {K A B H U V W E F Z : ℕ} (hA : 0<A) (hB : 0<B)
    (hV : V≤W) (hW : K^4*U<W)
    (h₀ : H*H≤F*U) (h₁ : A*A≤E*V) (h₂ : A*E≤Z*V)
    (h₃ : A*F≤Z*W) (h₄ : B*B≤Z*H) (h₅ : Z*W≤K*(A*B)) : False := by
  have h₆ : A^3 ≤ Z*V^2 := by
    calc
      A^3 = A*(A*A) := by ring
      _ ≤ A*(E*V) := Nat.mul_le_mul_left _ h₁
      _ = A*E*V := by ring
      _ ≤ Z*V*V := Nat.mul_le_mul_right _ h₂
      _ = _ := by ring
  have h₇ : A*B^4 ≤ Z^3*W*U := by
    calc
      _ = A*(B*B)^2 := by ring
      _ ≤ A*(Z*H)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₄ _)
      _ = A*Z^2*(H*H) := by ring
      _ ≤ A*Z^2*(F*U) := Nat.mul_le_mul_left _ h₀
      _ = Z^2*(A*F)*U := by ring
      _ ≤ Z^2*(Z*W)*U := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₃)
      _ = _ := by ring
  have h₈ : (A*B)^4 * W ≤ (A*B)^4 * (K^4*U) := by
    calc
      _ = (A^3*(A*B^4))*W := by ring
      _ ≤ (Z*V^2*(Z^3*W*U))*W := Nat.mul_le_mul_right _ (Nat.mul_le_mul h₆ h₇)
      _ ≤ (Z*W^2*(Z^3*W*U))*W := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hV _)))
      _ = (Z*W)^4*U := by ring
      _ ≤ (K*(A*B))^4*U := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₅ _)
      _ = _ := by ring
  exact hW.not_ge (Nat.le_of_mul_le_mul_left h₈ (by positivity))

theorem five (hr : 36000≤r) (he : ¬Decrease (2*(2*5*r)))
    (h : Cap 2 5 r 511) : False := by
  let t := (r+2)/3
  have ht : 12000≤t ∧ r≤3*t ∧ 3*t≤r+2 := by unfold t;omega
  have h₀ : a (5*t)*a (5*t) ≤ a (9*r)*a t := by
    exact (super he (x:=5) (y:=5) (d:=t) (by decide) (by decide) (by omega)
      (.inl (by decide)) (by omega)).trans (Nat.mul_le_mul_right _ (increasing.monotone (by omega)))
  have h₁ : a (2*r)*a (2*r) ≤ a (18*t)*a (2*t) := by
    have h' := super he (x:=3) (y:=3) (d:=2*t) (by decide) (by decide) (by omega)
      (.inl (by decide)) (by omega)
    rw [show 3*3*(2*t)=18*t by omega] at h'
    exact (Nat.mul_le_mul (increasing.monotone (by omega)) (increasing.monotone (by omega))).trans h'
  have h₂ : a (2*r)*a (18*t) ≤ a (2*(2*5*r)-2)*a (2*t) := by
    have h' := super he (x:=3) (y:=9) (d:=2*t) (by decide) (by decide) (by omega)
      (.inl (by decide)) (by omega)
    rw [show 9*(2*t)=18*t by omega] at h'
    exact (Nat.mul_le_mul_right _ (increasing.monotone (by omega))).trans
      (h'.trans (Nat.mul_le_mul_right _ (increasing.monotone (by omega))))
  have h₃ : a (2*r)*a (9*r) ≤ a (2*(2*5*r)-2)*a r :=
    (super he (x:=2) (y:=9) (d:=r) (by decide) (by decide) (by omega)
      (.inr (by decide)) (by omega)).trans (Nat.mul_le_mul_right _ (increasing.monotone (by omega)))
  have h₄ : a (5*r)*a (5*r) ≤ a (2*(2*5*r)-2)*a (5*t) := by
    have h' := super he (x:=3) (y:=3) (d:=5*t) (by decide) (by decide) (by omega)
      (.inl (by decide)) (by omega)
    exact (Nat.mul_le_mul (increasing.monotone (by omega)) (increasing.monotone (by omega))).trans
      (h'.trans (Nat.mul_le_mul_right _ (increasing.monotone (by omega))))
  have hw := Nat.mul_le_mul_right (a t) (high_double he ht.1 (by omega))
  rw [←mult_eq] at hw
  have h₅ := increasing (show 2*t < r by omega)
  unfold Cap at h
  exact five_cancel (K:=511) (pos _ (by omega)) (pos _ (by omega)) h₅.le (by omega) h₀ h₁ h₂ h₃ h₄ h

theorem eleven (hr : 12000≤r)
    (he : ¬Decrease (2*(2*11*r))) (h : Cap 2 11 r 262143) :
    False := by
  have h₁ := A211384Jump17.single (by simpa using he) h.swap (by decide) (by decide) (by omega)
    (x:=21) (by decide) (.inl (by decide)) (by omega)
  have h₂ := super he (x:=4) (y:=5) (d:=r) (by decide) (by decide)
    (by omega) (.inr (by decide)) (by omega)
  have h₃ := super he (x:=3) (y:=3) (d:=4*r) (by decide) (by decide)
    (by omega) (.inl (by decide)) (by omega)
  rw [show 3*(4*r)=12*r by omega] at h₃
  have h₄ := (Nat.mul_le_mul (increasing.monotone (show 11*r ≤ 12*r by omega))
    (increasing.monotone (show 11*r ≤ 12*r by omega))).trans
    (h₃.trans (Nat.mul_le_mul_right _ (increasing.monotone
      (show 3*3*(4*r) ≤ 2*(2*11*r)-2 by omega))))
  have h₅ := h₂.trans (Nat.mul_le_mul_right _ (increasing.monotone (show 4*5*r ≤ 21*r by omega)))
  have h₆ : a (5*r)≤262143^2*a (2*r) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (pos _ (show 0<4*r by omega))
      (Nat.mul_pos (pos _ (show 0<11*r by omega)) (pos r (by omega))))
    calc
      _ = (a (4*r)*a (5*r))*(a (11*r)*a r) := by ring
      _ ≤ (a (21*r)*a r)*(a (11*r)*a r) := Nat.mul_le_mul_right _ h₅
      _ ≤ (262143*a (11*r)*a r)*(a (11*r)*a r) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₁)
      _ = 262143*(a (11*r)*a (11*r))*(a r*a r) := by ring
      _ ≤ 262143*(a (2*(2*11*r)-2)*a (4*r))*(a r*a r) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₄)
      _ = 262143*a (4*r)*a r*(a (2*(2*11*r)-2)*a r) := by ring
      _ ≤ 262143*a (4*r)*a r*(262143*(a (2*r)*a (11*r))) := Nat.mul_le_mul_left _ h
      _ = _ := by ring
  have h₇ := Nat.mul_le_mul_right (a (2*r)) (high_double he
    (show 12000 ≤ 2*r by omega) (by omega))
  rw [←mult_eq] at h₇
  have := increasing (show 2*(2*r) < 5*r by omega)
  omega

end A211384Jump17
#print axioms A211384Jump17.eleven
#print axioms A211384Jump17.five
