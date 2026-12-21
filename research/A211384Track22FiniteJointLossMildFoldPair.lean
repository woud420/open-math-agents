import A211384Track22FiniteJointLossMildFoldHigh

/-!
# Three pairings of prime deletions for the least factor five
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_fold_five (h : Prior n) (hx : 0<x) (hn : 5*x≤n)
    (hi : JointFoldRow x i) (hj : JointFoldRow x j) (hd : JointFoldRow x d)
    (hl : 7≤ i) (hg : 11≤j) (ho : ¬2∣j) (hu : j≤99)
    (h₁ : 10*d≤(j-1)*i) (h₂ : 11≤ i ∧ d≤j ∨ 5*d≤3*j) :
    jointFold x i*jointFold x j≤a (5*x-1)*jointFoldBase x d := by
  have hh : 5*d≤j/2*i := by
    have h₀ := Nat.mul_le_mul_right i (by omega : j-1≤2*(j/2))
    rw [Nat.mul_assoc] at h₀
    omega
  by_cases hv : 11≤ i ∧ d≤j
  · exact h.joint_fold_pair hx hn hi hj hd (by omega : 0<j/2) (by decide : 0<5)
      (by omega) hh (by omega) (by omega) (by omega) (by omega)
  exact h.joint_fold_pair hx hn hi hj hd (by omega : 0<j/2) (by decide : 0<3)
    (by omega) hh (by omega) (by omega) (by omega) (by omega)

theorem Prior.joint_fold_same (h : Prior n) (hx : 0<x) (hn : 5*x≤n)
    (hi : JointFoldRow x i) (hj : JointFoldRow x j)
    (hl : 11≤ i ∨ i=7) (hg : 11≤j) (hh : i<j) (ha : i=7 → 13≤j) :
    jointFold x i*jointFold x j≤a (5*x-1)*jointFoldBase x i := by
  by_cases ht : 11≤ i
  · exact h.joint_fold_pair hx hn hi hj hi (by decide : 0<5) (by decide : 0<5)
      (by decide) (by omega) (by omega) (by omega) (by omega) (by decide)
  have hk : i=7 := by omega
  exact h.joint_fold_pair hx hn hi hj hi (by decide : 0<5) (by decide : 0<3)
    (by decide) (by omega) (by omega) (by omega) (by omega) (by decide)

theorem Prior.joint_fold_close (h : Prior n) (hx : 0<x) (hn : 5*x≤n)
    (hi : JointFoldRow x i) (hj : JointFoldRow x j)
    (hl : 11≤ i) (hg : 13≤j) (ho : ¬2∣j) (hu : j≤99) :
    jointFold x i*jointFold x j≤a (5*x-1)*jointFoldBase x j := by
  have he := Nat.mul_le_mul_left (j-1) hl
  exact h.joint_fold_five hx hn hi hj hj (by omega) (by omega) ho hu
    (by omega) (.inl ⟨hl,le_refl _⟩)

theorem Prior.joint_fold_narrow (h : Prior n) (hx : 0<x) (hn : 5*x≤n)
    (hi : JointFoldRow x i) (hj : JointFoldRow x j)
    (hl : 26≤ i) (hg : i≤j) :
    jointFold x i*jointFold x j≤a (2*x)*jointFoldBase x i := by
  exact le_trans (h.joint_fold_pair hx (by omega : 2*x≤n) hi hj hi (by decide : 0<5)
    (by decide : 0<5) (by decide) (by omega) (by omega) (by omega) (by omega) (by decide))
    (Nat.mul_le_mul_right _ (term_mono (by omega)))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_fold_five
#print axioms A211384Rounding.Prior.joint_fold_same
#print axioms A211384Rounding.Prior.joint_fold_close
#print axioms A211384Rounding.Prior.joint_fold_narrow
