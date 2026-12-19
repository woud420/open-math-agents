import A211384Track22JointManySegment

/-!
# Combining the finite table with geometric compression
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A H : Nat} {l : List Nat}

def ManyCost (A b H x y z : Nat) :=
  ∃ k, ManyBill A (manyBase b H) x y k 1 ∧ 10000*k≤z*(y.log2-x.log2)

theorem ManyCost.weaken (h : ManyCost A b H x y i) (hi : i≤j) :
    ManyCost A b H x y j :=
  let ⟨k,hk,ht⟩ := h
  ⟨k,hk,Nat.le_trans ht (Nat.mul_le_mul_right _ hi)⟩

theorem ManyCost.min (h₁ : ManyCost A b H x y i) (h₂ : ManyCost A b H x y j) :
    ManyCost A b H x y (min i j) := by
  rcases Nat.le_total i j with h|h
  · rwa [Nat.min_eq_left h]
  rwa [Nat.min_eq_right h]

theorem FiveTable.many (h : FiveTable n b A H) (hb : 0<b)
    (hx : 1<x) (hy : x≤y) (ht : 10^10≤y) (ha : y≤A) (hc : FiveEnough b A i y)
    (hi : 2≤i) (hu : i≤11) : ManyCost A b H x y (fiveRate i*manyScale) := by
  obtain ⟨k,⟨l,hl,hs,he⟩,hk⟩ := h.interval hx hy ht ha hc hi hu
  refine ⟨manyScale*k,⟨l,hl,hs,?_⟩,?_⟩
  · have hv := Nat.pow_le_pow_left he manyScale
    rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm k manyScale,Nat.pow_mul] at hv
    apply Nat.le_trans hv
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    rw [Nat.pow_mul (manyBase b H)]
    apply Nat.pow_le_pow_left
    rw [Nat.mul_pow,manyBase,Nat.mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega : 0<b)
      (by have := Nat.pow_pos (n:=30) (by decide : 0<2);unfold manyScale;omega : 12≤12*manyScale)) _)
  have hh' := Nat.mul_le_mul_left manyScale hk
  rw [Nat.mul_left_comm manyScale 10000,←Nat.mul_assoc manyScale (fiveRate _),
    Nat.mul_comm manyScale (fiveRate _)] at hh'
  exact hh'

theorem many_short_check (h : p%3=1) (hi : i≤2) (hj : j<i) :
    manyLevel p i j=i+j+2 ∧ manyWeight p i j=fiveRate (i+j+2)*manyScale := by
  rcases (show (i=1 ∧ j=0) ∨ (i=2 ∧ j=0) ∨ (i=2 ∧ j=1) by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [manyWeight,manyLevel,manyDepth,manyLoss,manyExtra,h,if_true] <;> decide

end A211384Rounding
#print axioms A211384Rounding.ManyCost.weaken
#print axioms A211384Rounding.ManyCost.min
#print axioms A211384Rounding.FiveTable.many
#print axioms A211384Rounding.many_short_check
