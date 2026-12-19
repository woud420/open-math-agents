import A211384Track22EdgeLine

/-!
# A four-case estimate at the larger of two rounding arguments
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem side_cases (x k g b : Nat) :
    side x k g b*b ≤ 2*x ∨ side x k g b ≤ k := by
  by_cases h : k*b≤x
  · left
    have := scaled_upper b x k g
    omega
  right
  unfold side roundTo
  rw [Nat.div_eq_of_lt (by omega : x<k*b),Nat.zero_add,Nat.one_mul]
  exact Nat.div_mul_le_self ..

theorem edge_product {f g l : Nat}
    (hb : 0<b) (ht : b≤t) (hx : x≤t)
    (hu : u*t ≤ 2*f ∨ u≤k) (hv : v*t ≤ 2*g ∨ v≤d)
    (h₁ : 2*f*(2*g) ≤ l*b)
    (h₂ : 2*f*d ≤ l) (h₃ : k*(2*g) ≤ l)
    (h₄ : k*d*x ≤ l) :
    u*v*x ≤ l := by
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · apply Nat.le_of_mul_le_mul_right _ hb
    refine Nat.le_trans ?_ h₁
    have hs := Nat.mul_le_mul (Nat.le_trans (Nat.mul_le_mul_left _ hx) hu)
      (Nat.le_trans (Nat.mul_le_mul_left _ ht) hv)
    rwa [Nat.mul_mul_mul_comm,←Nat.mul_assoc] at hs
  · rw [Nat.mul_right_comm]
    exact Nat.le_trans (Nat.mul_le_mul (Nat.le_trans (Nat.mul_le_mul_left _ hx) hu) hv) h₂
  · rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul hu (Nat.le_trans (Nat.mul_le_mul_left _ hx) hv)) h₃
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hu hv)) h₄

theorem Test.combine {r : Test} (hx : r.fits r.value) (hb : r.fits b) :
    r.fits (max b r.value) := by
  rcases Nat.le_total b r.value with h|h
  · rwa [Nat.max_eq_right h]
  rwa [Nat.max_eq_left h]

end A211384Rounding
#print axioms A211384Rounding.side_cases
#print axioms A211384Rounding.edge_product
#print axioms A211384Rounding.Test.combine
