import A211384Track22FinitePowerProductPrime

/-!
# Lifting an exact multiplication to the previous index

Let x>p. When a(x) is coprime to X−1,
the value at (p−1)x is at least (X−1)a(x), forcing
Q_p(x−1) ≥ X. If Q_p(x)=X and (X+1)J(x)≤a(x),
then Q_p(x−1)=X. The jump at px is then bounded by XJ(x).
-/

namespace A211384Rounding.PowerLoss

variable {p x d y i j c k r n : ℕ}

theorem before_product (hp : p.Prime) (hl : 3 ≤ p) (hx : p < x)
    (hc : (a x).Coprime (a (p-1))) :
    a p*a (x-1) ≤ a (p*(x-1)) := by
  have h₁ := crossing_lower hp.one_lt (by omega : 0 < x) hc.symm
  have h₂ := strict_index (show (p-1)*x < p*(x-1) by
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_sub,Nat.mul_one]
    have := Nat.le_mul_of_pos_left x hp.pos
    omega)
  have h₃ := (Nat.mul_le_mul_left (a (p-1)) (term_mono (Nat.sub_le x 1))).trans h₁
  rw [← quot p (x-1)] at h₂
  have h₄ := Nat.lt_of_mul_lt_mul_right (h₃.trans_lt h₂)
  rw [←quot,prime_step (prime_iff.mpr hp) hl]
  exact Nat.mul_le_mul_right _ h₄

theorem previous_exact (hp : p.Prime) (hl : 3 ≤ p) (hx : p < x)
    (hc : (a x).Coprime (a (p-1))) (ht : a (p*x)=a p*a x)
    (hw : (a p+1)*(a x-a (x-1)) ≤ a x) :
    Q p (x-1) = a p ∧ a (p*x)-a (p*x-1) < a p*(a x-a (x-1)) := by
  have h₁ := before_product hp hl hx hc
  have h₂ := strict_index (show p*(x-1) < p*x-1 by
    rw [Nat.mul_sub,Nat.mul_one]
    have := Nat.le_mul_of_pos_left x hp.pos
    omega)
  have h₃ := strict_index (Nat.sub_lt (Nat.mul_pos hp.pos (by omega : 0 < x))
    (by decide : 0 < 1))
  have h₄ := term_mono (Nat.sub_le x 1)
  rw [← quot] at h₁
  rw [← quot] at h₂
  rw [ht] at h₃
  have h₅ := Nat.le_of_mul_le_mul_right h₁ (positive (by omega))
  have h₆ := Nat.mul_le_mul_left (a p) h₄
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_sub] at hw
  have h₇ : Q p (x-1) = a p := by
    by_contra! h
    have := Nat.mul_le_mul_right (a (x-1)) (show a p+1 ≤ Q p (x-1) by omega)
    rw [Nat.add_mul,Nat.one_mul] at this
    omega
  rw [h₇] at h₂
  exact ⟨h₇,by rw [ht,Nat.mul_sub];omega⟩

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.previous_exact
