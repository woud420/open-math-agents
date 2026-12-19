import A211384Track22Third

/-!
# The exceptional even case with second prime five
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem extract_cost (hv : 0<v) (hc : a (2*v)*a (5*v)≤d*a (5*x)*a x)
    (ht : a (5*x)*a x≤d*(a (2*x)*a t)) (hl : t≤2*v) :
    a (5*v)≤d*d*a (2*x) := by
  rw [Nat.mul_assoc d] at hc
  have hu := Nat.le_trans hc (Nat.mul_le_mul_left _ ht)
  have hh := Nat.le_trans hu (Nat.mul_le_mul_left d (Nat.mul_le_mul_left d
    (Nat.mul_le_mul_left _ (term_mono hl))))
  rw [←Nat.mul_assoc d d,←Nat.mul_assoc (d*d),Nat.mul_comm _ (a (2*v))] at hh
  exact Nat.le_of_mul_le_mul_left hh (positive (by omega))

theorem Prior.five_cost (h : Prior n) (hx : 20≤x) (hy : 4*(5*x)<n)
    (hc : a (4*(5*x))*a x≤d*(a (2*x)*a (5*x))) :
    ∃ v, 5*x≤6*v ∧ a (5*v)≤d*d*a (2*x) := by
  let t := (5*x+2)/3
  let v := (5*x+5)/6
  have ht := h.third_cost hy (by omega) (by unfold t;omega : 3*t≤5*x+2)
    (by unfold t;omega) hc
  have hu := h.to_twice (by omega) hy (by decide) hc
  have hv : 5*x≤6*v ∧ 6*v≤5*x+5 := by unfold v;omega
  have hi := h.product (by decide : 0<2) (by decide : 0<5) (by omega : 1<v)
    (.inr (by decide)) (by omega)
  have hh := Nat.le_trans hi (Nat.mul_le_mul
    (Nat.le_trans (term_mono (by omega)) hu) (term_mono (by omega : v≤x)))
  exact ⟨v,hv.1,extract_cost (by omega) hh ht (by unfold t;omega)⟩

theorem Prior.three_cost (h : Prior n) (hx : 3≤x) (hy : 4*(3*x)<n)
    (hc : a (4*(3*x))*a x≤d*(a (2*x)*a (3*x))) :
    a (5*x)≤d*d*a (2*x) := by
  have ht := h.third_cost hy (by omega) (by omega : 3*x≤3*x+2) (by omega) hc
  rw [←Nat.mul_assoc d] at ht
  have he := Nat.le_of_mul_le_mul_right ht (positive (by omega))
  have hu := h.to_twice (by omega) hy (by decide) hc
  rw [Nat.mul_assoc]
  exact Nat.le_trans hu (Nat.mul_le_mul_left _ he)

end A211384Rounding
#print axioms A211384Rounding.extract_cost
#print axioms A211384Rounding.Prior.five_cost
#print axioms A211384Rounding.Prior.three_cost
