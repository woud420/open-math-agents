import A211384Direct21Det

/-!
# Removing the two denominators

Use arbitrary positive multipliers α, β clearing the two rational
numbers a(kj)/Q_k(p) and a(dj)/Q_d(e). In the non-flat cases of the
determinant lemma either αβ > Q_d(e), or αβ·D > Q_k(p).
-/

namespace A211384Direct21
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

variable {L K D b e j w r s z c α β : ℕ}

private theorem lower (hu : 0<U)
    (hy : 0<Y) (ha : 0<α) (hb : 0<β)
    (h₁ : U∣α*X) (h₂ : L∣β*Y) :
    U*L≤α*β*Nat.gcd (U*Y) (L*X) := by
  have h₃ : U*L∣α*β*(U*Y) := by
    rw [show α*β*(U*Y)=U*(α*(β*Y)) by ring]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right h₂ _)
  have h₄ : U*L∣α*β*(L*X) := by
    rw [show α*β*(L*X)=(β*(α*X))*L by ring]
    exact mul_dvd_mul_right (dvd_mul_of_dvd_right h₁ _) _
  have h₅ := Nat.dvd_gcd h₃ h₄
  rw [Nat.gcd_mul_left] at h₅
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos ha hb)
    (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hu hy))) h₅

theorem cleared (hj : 2≤j) (hk : 2≤k) (hd : 2≤d) (hs : k*j<e)
    (hp : a p=a (d*j)+1) (hu : a (d*e)+v=a (k*p)+u)
    (ho : u=0 ∧ v=1 ∨ u=1 ∧ v=0)
    (ha : 0<α) (hb : 0<β) (hx : mult k p∣α*a (k*j)) (hy : mult d e∣β*a (d*j)) :
    (Endpoints k p d j e ∧ mult d (k*j)=mult d e) ∨
    mult d e<α*β ∨ mult k p<α*β*(a e-a (k*j)) := by
  have hp' : 0<p := by
    by_contra! hh
    have := increasing.monotone (show p≤d*j by omega)
    omega
  have h₁ := hk.trans (mult_lower hp' k)
  have h₂ := hd.trans (mult_lower (by omega : 0<e) d)
  have h₃ := increasing hs
  have h₄ : mult k p*mult d e≤α*β*factor k p d j e :=
    lower (by omega)
      (pos _ (Nat.mul_pos (by omega) (by omega))) ha hb hx hy
  rcases determinant hj (by omega) (by omega) hs hp hu ho with h|h|h
  · exact .inl h
  · have h₅ := Nat.mul_le_mul_left (mult d e)
      (show 1≤a e-a (k*j) by omega)
    rw [mul_one] at h₅
    have h₆ : factor k p d j e< mult k p := by omega
    have h₇ := h₄.trans_lt (Nat.mul_lt_mul_of_pos_left h₆ (Nat.mul_pos ha hb))
    rw [mul_comm (mult k p)] at h₇
    exact .inr (.inl (Nat.lt_of_mul_lt_mul_right h₇))
  have h₅ : factor k p d j e< mult d e*(a e-a (k*j)) := by omega
  have h₆ := h₄.trans_lt (Nat.mul_lt_mul_of_pos_left h₅ (Nat.mul_pos ha hb))
  rw [mul_comm (mult d e),←mul_assoc (α*β)] at h₆
  exact .inr (.inr (Nat.lt_of_mul_lt_mul_right h₆))

end A211384Direct21
#print axioms A211384Direct21.cleared
