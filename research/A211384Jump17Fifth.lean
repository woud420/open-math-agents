import A211384Jump17Three

/-!
# A sixth of the common factor handles the pair 2 and 5

At t=⌈r/6⌉ compare the intervals at t,2t,4t,5t,10t and r.
The sixth power of the target ratio dominates Q₃(t).
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple
set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
variable {N n p q x y k K r d l m t : ℕ}

private theorem combine {B D G H L P R W X Y Z U : ℕ}
    (hb : 0<B) (hd : 0<D)
    (h₁ : U*B≤G) (h₂ : D*H≤L*B) (h₃ : G*X≤L*D)
    (h₄ : H*L≤R*W) (h₅ : R*X≤Z*W) (h₆ : X^2≤P*D)
    (h₇ : X*P≤Z*D) (h₈ : D≤W) (h₉ : Y^2≤Z*H) :
    U*(X*Y)^6 ≤ (Z*W)^6 := by
  have h₀ : U*H*X ≤ L^2 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hb hd)
    calc
      _ = U*B*(D*H)*X := by ring
      _ ≤ G*(L*B)*X := Nat.mul_le_mul_right _ (Nat.mul_le_mul h₁ h₂)
      _ = G*X*(L*B) := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ h₃).trans_eq (by ring)
  have h₁₀ : U*(H*X)^3 ≤ Z^2*W^4 := by
    calc
      _ = U*H*X*(H*X)^2 := by ring
      _ ≤ L^2*(H*X)^2 := Nat.mul_le_mul_right _ h₀
      _ = (H*L*X)^2 := by ring
      _ ≤ (R*W*X)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h₄) _
      _ = (R*X*W)^2 := by ring
      _ ≤ _ := (Nat.pow_le_pow_left (Nat.mul_le_mul_right W h₅) 2).trans_eq (by ring)
  have h₁₁ : X^3 ≤ Z*W^2 := by
    calc
      _ = X*X^2 := by ring
      _ ≤ X*(P*D) := Nat.mul_le_mul_left _ h₆
      _ = X*P*D := by ring
      _ ≤ Z*D*D := Nat.mul_le_mul_right _ h₇
      _ ≤ _ := (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₈) h₈).trans_eq (by ring)
  calc
    _ = U*X^6*(Y^2)^3 := by ring
    _ ≤ U*X^6*(Z*H)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₉ _)
    _ = U*(H*X)^3*X^3*Z^3 := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.mul_le_mul h₁₀ h₁₁)).trans_eq (by ring)

theorem sixth (hr : 70≤r) (he : ¬Decrease (2*(2*5*r)))
    (ht : r≤6*t) (hu : 6*t≤r+5) :
    mult 3 t * (a (2*r)*a (5*r))^6 ≤ (a (2*(2*5*r)-2)*a r)^6 := by
  apply combine (B:=a (2*t)) (D:=a (4*t)) (G:=a (8*t)) (H:=a (10*t))
    (L:=a (25*t)) (P:=a (36*t)) (R:=a (9*r)) (pos _ (by omega)) (pos _ (by omega))
  · have h := super he (x:=2) (y:=3) (d:=t) (by decide) (by decide) (by omega)
      (.inr (by decide)) (by omega)
    apply Nat.le_of_mul_le_mul_right _ (pos _ (show 0<t by omega))
    rw [mul_comm (mult 3 t),mul_assoc,←mult_eq]
    exact h.trans (Nat.mul_le_mul_right _ (increasing.monotone (by omega)))
  · have h := super he (x:=2) (y:=5) (d:=2*t) (by decide) (by decide) (by omega)
      (.inr (by decide)) (by omega)
    rw [show 2*(2*t)=4*t by omega,show 5*(2*t)=10*t by omega] at h
    exact h.trans (Nat.mul_le_mul_right _ (increasing.monotone (by omega)))
  · have h := super he (x:=2) (y:=3) (d:=4*t) (by decide) (by decide) (by omega)
      (.inr (by decide)) (by omega)
    rw [show 2*(4*t)=8*t by omega] at h
    exact (Nat.mul_le_mul_left _ (increasing.monotone (by omega))).trans
      (h.trans (Nat.mul_le_mul_right _ (increasing.monotone (by omega))))
  · have h := super he (x:=2) (y:=5) (d:=5*t) (by decide) (by decide) (by omega)
      (.inr (by decide)) (by omega)
    rw [show 2*(5*t)=10*t by omega, show 5*(5*t)=25*t by omega] at h
    exact h.trans (Nat.mul_le_mul (increasing.monotone (by omega)) (increasing.monotone (by omega)))
  · have h := super he (x:=9) (y:=2) (d:=r) (by decide) (by decide) (by omega)
      (.inl (by decide)) (by omega)
    exact h.trans (Nat.mul_le_mul_right _ (increasing.monotone (by omega)))
  · have h := super he (x:=3) (y:=3) (d:=4*t) (by decide) (by decide) (by omega)
      (.inl (by decide)) (by omega)
    rw [sq]
    exact (Nat.mul_le_mul (increasing.monotone (by omega)) (increasing.monotone (by omega))).trans
      (h.trans_eq (by rw [show 3*3*(4*t)=36*t by omega]))
  · have h := super he (x:=3) (y:=9) (d:=4*t) (by decide) (by decide) (by omega)
      (.inl (by decide)) (by omega)
    rw [show 9*(4*t)=36*t by omega] at h
    exact (Nat.mul_le_mul_right _ (increasing.monotone (by omega))).trans
      (h.trans (Nat.mul_le_mul_right _ (increasing.monotone (by omega))))
  · exact increasing.monotone (by omega)
  have h := super he (x:=3) (y:=3) (d:=10*t) (by decide) (by decide) (by omega)
    (.inl (by decide)) (by omega)
  rw [sq]
  exact (Nat.mul_le_mul (increasing.monotone (by omega)) (increasing.monotone (by omega))).trans
    (h.trans (Nat.mul_le_mul_right _ (increasing.monotone (by omega))))

theorem sixth_floor (hr : 250000<r) (he : ¬Decrease (2*(2*5*r))) :
    2^20 * (a (2*r)*a (5*r)) < a (2*(2*5*r)-2)*a r := by
  let t := (r+5)/6
  have ht : r≤6*t ∧ 6*t≤r+5 ∧ 41666≤t := by unfold t;omega
  have h₁ : (2^20)^6< mult 3 t := by
    by_cases hs : 48000≤t
    · exact lt_of_lt_of_le (by decide) (high_triple he hs (by omega))
    have h : (2^20)^6*a 48000 < a (3*41666) := by
      rw [←table_eq _ (by decide) (by decide),←table_eq _ (by decide) (by decide)]
      decide +kernel
    have h₀ := (Nat.mul_le_mul_left _ (increasing.monotone (show t≤48000 by omega))).trans_lt
      (h.trans_le (increasing.monotone (by omega : 3*41666 ≤ 3*t)))
    rw [mult_eq 3 t] at h₀
    exact Nat.lt_of_mul_lt_mul_right h₀
  have h₂ := sixth (by omega) he ht.1 ht.2.1
  by_contra! h
  have h₃ := h₂.trans (Nat.pow_le_pow_left h 6)
  rw [mul_pow (2^20)] at h₃
  exact h₁.not_ge (Nat.le_of_mul_le_mul_right h₃
    (pow_pos (Nat.mul_pos (pos _ (by omega)) (pos _ (by omega))) _))

theorem effective (hp : p.Prime) (hq : q.Prime) (ho : p<q) (hr : 1<r)
    (hm : 2500000<p*q*r) (he : ¬Decrease (2*(p*q*r))) :
    262143*(a (p*r)*a (q*r)) < a (2*(p*q*r)-2)*a r := by
  by_cases hf : p≠2 ∨ q≠5
  · exact lt_of_not_ge (no_cap_strong hf hp hq ho hr hm he)
  push Not at hf
  obtain ⟨rfl,rfl⟩ := hf
  exact (Nat.mul_le_mul_right _ (show 262143≤2^20 by decide)).trans_lt (sixth_floor (by omega) he)

end A211384Jump17
#print axioms A211384Jump17.sixth
#print axioms A211384Jump17.sixth_floor
#print axioms A211384Jump17.effective
