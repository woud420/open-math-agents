import A211384Track22OriginSharpLeft

/-!
# A square lower bound with leading coefficient one at a binary peak
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem SharpPrice.swap (h : SharpPrice q p z) (hz : 0<z) (hp : 0<p) :
    SharpPrice p q z := by
  unfold SharpPrice at *
  rw [slots_swap] at h
  apply Nat.lt_of_mul_lt_mul_right (a:=Q q z)
  have ht := Nat.mul_lt_mul_of_pos_right h (q_pos hp hz)
  rw [Nat.mul_right_comm _ (a z),Nat.mul_assoc _ (Q q (p*z)),←ratio_swap hz] at ht
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
    (Nat.lt_of_lt_of_le ht (Nat.le_of_eq (by ac_rfl)))

theorem Peak.sharp (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hj : 2≤slots p q z) (hl : RowPaid p q z) : SharpPrice p q z := by
  obtain ⟨_,h₁,h₂⟩ := h.step_resets (by omega) (by omega) hs hf
  rcases hs with hs|hs
  · exact h.sharp_left hz hs hf hj hl
  refine SharpPrice.swap (h.symm.sharp_left hz ?_ ((h.symm.crossing (by omega)).reset h₂ h₁ (by omega))
    (by rwa [slots_swap]) hl.swap) (by omega) (by have := h.pair.left.large;omega)
  simp only [Test.second,Test.first,test,T,G,C,L] at hs ⊢
  rw [Nat.mul_comm q p,Nat.gcd_comm (Q q z),Nat.lcm_comm (a (q*z)),
    Nat.mul_comm (Q q (z-1))]
  exact hs

theorem SharpPrice.square (h : SharpPrice p q z)
    (hh : a (z-1)<2*(slots p q z+1)) (hy : 20≤a (z-1)) :
    Q p z*(a (z-1)+1)^2<Q p (q*z)*a z := by
  let Y := a (z-1)
  let J := slots p q z
  have hn : Y≤2*J+1 := by unfold Y J; omega
  have hw : 2≤J := by unfold J;omega
  have he : 3*(Y+1)≤8*J := by omega
  have hu := Nat.mul_le_mul_right (Y+1) he
  have hv := Nat.mul_le_mul_right ((Y+1)^2) (by omega : Y+2+2*J≤4*J+3)
  have ha : (Y+2+2*J)*(Y+1)^2≤4*J*(Y+2)^2 := by
    rw [Nat.add_mul (4*J)] at hv
    rw [Nat.mul_assoc 3,←Nat.pow_two] at hu
    have h₀ : 4*J*(Y+2)^2=4*J*(Y+1)^2+8*J*(Y+1)+4*J := by grind
    omega
  apply Nat.lt_of_mul_lt_mul_left (a:=Y+2+2*J)
  unfold SharpPrice at h
  rw [Nat.mul_left_comm (Y+2+2*J)]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ ha)
    (Nat.lt_of_le_of_lt (Nat.le_of_eq (by unfold J Y;ac_rfl))
      (Nat.lt_of_lt_of_le h (Nat.le_of_eq (by unfold J Y;ac_rfl))))

theorem Peak.binary_above_square (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) :
    Q 2 z*(a (z-1)+1)^2<Q 2 (q*z)*a z ∧ (a (z-1)+1)^2<modulus z := by
  have hy := step_base_size (by omega : 26≤z)
  have ht := (h.sharp hz hs hf (by omega) (h.row_paid hz)).square hh (by omega)
  refine ⟨ht,?_⟩
  rw [←(h.step_resets (by omega) (by omega) hs hf).1]
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le ht
    (Nat.mul_le_mul_right _ (Nat.le_of_lt h.loss)))

end A211384Rounding
#print axioms A211384Rounding.SharpPrice.swap
#print axioms A211384Rounding.Peak.sharp
#print axioms A211384Rounding.SharpPrice.square
#print axioms A211384Rounding.Peak.binary_above_square
