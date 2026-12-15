import A211384ScalePrimeReduction

/-!
# The least product and reallocating any factor of its smaller coordinate
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {x y u v i j P m k d e : ℕ}

/-- First minimize the product, then the first index, over all pairs at level P. -/
structure FirstBelow (u v P : ℕ) : Prop extends Below u v P where
  first : ∀ {i j : ℕ}, i*j < u*v → ¬Below i j P
  leftmost : ∀ {i j : ℕ}, i*j = u*v → i < u → ¬Below i j P

theorem Below.first_product (h : Below x y P) :
    ∃ u v, u*v ≤ x*y ∧ FirstBelow u v P := by
  classical
  have h₀ : ∃ n, ∃ u v, u*v=n ∧ Below u v P := ⟨x*y,x,y,rfl,h⟩
  have h₁ := Nat.find_spec h₀
  obtain ⟨v,hv,h₂⟩ := Nat.find_spec h₁
  let u := Nat.find h₁
  change u*v=Nat.find h₀ at hv
  refine ⟨u,v,hv.le.trans (Nat.find_min' h₀ ⟨x,y,rfl,h⟩),h₂,?_,?_⟩
  · intro i j hij hh
    exact Nat.find_min h₀ (hij.trans_eq hv) ⟨i,j,rfl,hh⟩
  intro i j hij hi hh
  exact Nat.find_min h₁ hi ⟨j,hij.trans hv,hh⟩

theorem FirstBelow.order (h : FirstBelow u v P) : u ≤ v := by
  by_contra! hh
  exact h.leftmost (mul_comm ..) hh h.symm

theorem FirstBelow.threshold (h : FirstBelow u v P) : Threshold u v P := by
  refine ⟨h.toBelow,?_⟩
  intro i j hi hj hij hh
  rcases hi.eq_or_lt with rfl|hi'
  · exact h.first (Nat.mul_lt_mul_of_pos_left (by omega) hh.left) hh
  exact h.first ((Nat.mul_lt_mul_of_pos_right hi' hh.right).trans_le (Nat.mul_le_mul_left _ hj)) hh

theorem FirstBelow.exchange (h : FirstBelow u v P) (hu : u=m*d) (hm : 2 ≤ m) :
    mult m v < mult m d := by
  have hd : 0 < d := Nat.pos_of_mul_pos_left (hu ▸ h.left)
  have h₁ : d < u := by
    rw [hu]
    simpa using Nat.mul_lt_mul_of_pos_right (show 1 < m by omega) hd
  have h₂ : d*(m*v)=u*v := by rw [hu];ring
  have h₃ : a d*a (m*v) ≤ P*a (u*v) := by
    by_contra! hh
    exact h.leftmost h₂ h₁ ⟨hd,Nat.mul_pos (by omega) h.right,by rwa [h₂]⟩
  have h₄ := h₃.trans_lt h.small
  rw [hu,mult_eq m d,mult_eq m v,mul_left_comm,←mul_assoc] at h₄
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right h₄)

end A211384Global
#print axioms A211384Global.Below.first_product
#print axioms A211384Global.FirstBelow.exchange
