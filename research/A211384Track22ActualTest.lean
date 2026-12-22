import A211384Track22ActualLate

/-!
# Comparing normalized growth on the powers of a fixed base
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

/-- Compare A(j)^(1/(j-d)) with A(k)^(1/(k-d)) using natural powers only. -/
def weight (b c k : ℕ) := c*a (b^k)

def Rising (b c d i r : ℕ) : Prop :=
  ∀ j, i ≤ j → j < r → weight b c j ≤ R b j^(j-d)

theorem step_weight (b c j : ℕ) :
    weight b c (j+1) = weight b c j * R b j := by
  rw [weight,weight,Nat.mul_assoc,Nat.mul_comm (a _),R_eq]

theorem compare_steps (hd : d < j)
    (hh : weight b c j ≤ R b j^(j-d)) :
    weight b c j^(j+1-d) ≤ weight b c (j+1)^(j-d) ∧
    weight b c (j+1) ≤ R b j^(j+1-d) := by
  rw [show j+1-d=j-d+1 by omega,step_weight,Nat.mul_pow,Nat.pow_succ,Nat.pow_succ]
  exact ⟨Nat.mul_le_mul_left _ hh, Nat.mul_le_mul_right _ hh⟩

theorem compare_trans (hw : 0 < w)
    (h : x^w ≤ y^u) (g : y^v ≤ z^w) : x^v ≤ z^u := by
  apply (Nat.pow_le_pow_iff_left hw.ne').mp
  rw [←Nat.pow_mul, Nat.mul_comm v w, Nat.pow_mul, ←Nat.pow_mul z, Nat.mul_comm u w, Nat.pow_mul]
  have ht := Nat.pow_le_pow_left h v
  rw [←Nat.pow_mul y,Nat.mul_comm u v,Nat.pow_mul] at ht
  exact ht.trans (Nat.pow_le_pow_left g u)

theorem Rising.order (h : Rising b c d i r) (hd : d < i)
    (hk : i ≤ k) (hl : k ≤ l) (hr : l ≤ r) :
    weight b c k ^ (l-d) ≤ weight b c l ^ (k-d) := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases he : k=l+1
    · rw [he]
    exact compare_trans (by omega : 0 < l-d) (ih (by omega) (by omega))
      (compare_steps (by omega) (h l (by omega) (by omega))).1

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.step_weight
#print axioms A211384Rounding.LastFall.compare_steps
#print axioms A211384Rounding.LastFall.compare_trans
#print axioms A211384Rounding.LastFall.Rising.order
