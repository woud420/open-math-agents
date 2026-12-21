import A211384Track22FiniteJointLossMildDuoPaid

/-!
# The squared estimate contradicts the nearby jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_duo_square {K X T Y : Nat} (hy : 0<Y) (hx : Y^2<X)
    (hm : (256*(K*X))^2*T≤Y^7) : 65536*K^2*T≤Y^3 := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=4) hy)
  have hi := Nat.mul_le_mul_right T (Nat.pow_le_pow_left (Nat.mul_le_mul_left (256*K) hx.le) 2)
  rw [Nat.mul_assoc 256 K X] at hi
  exact le_trans (le_of_eq (by ring)) (le_trans hi (le_trans hm (le_of_eq (by ring))))

theorem joint_duo_cut {A D K Y T V X : Nat}
    (h₁ : K*Y^2*V<52488*D) (h₂ : A≤K^3*Y)
    (hy : 0<X) (h₃ : Y^2≤X) (h₄ : 65536*K^2*T≤Y^3) :
    A*V*T<D*X := by
  apply Nat.lt_of_mul_lt_mul_left _ (a:=52488)
  have hg := Nat.mul_le_mul_left (K*Y*V)
    (le_trans (Nat.mul_le_mul_right (K^2*T) (by decide : 52488≤65536))
      (le_trans (le_of_eq (by ac_rfl)) h₄))
  have hf := Nat.mul_le_mul_left (K*Y^2*V) h₃
  have h₅ := Nat.mul_lt_mul_of_pos_right h₁ hy
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₂)))
    (lt_of_le_of_lt (le_trans (le_of_eq (by ring)) hg)
    (lt_of_le_of_lt (le_trans (le_of_eq (by ring)) hf)
    (lt_of_lt_of_le h₅ (le_of_eq (by ring)))))

theorem Peak.joint_duo_strict (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) (hq : 41≤q)
    (hq' : q≤43) (he : a (q*(z/5))≤1458*a (6*x)) (ht : 6*x<q*(z/5))
    (hu : q*(z/5)≤6*x+3) (ha : a (6*x)=modulus (6*x))
    (hd' : JointDuoRange (z/5) i j) (hi : 0< i) (hj : 0<j)
    (hp : (∏ p∈jointMarginSet (6*x),Q 2 (3*x/p))=Q 2 i*Q 2 j) : False := by
  have hv := Nat.mul_le_mul_right (z/5) hq'
  have hv' := Nat.mul_le_mul_right (z/5) hq
  have h₅' := Nat.mul_div_cancel' h₅
  have hx : z≤x := by clear * - hu h₅' hv' hz;omega
  have hy : 2*x≤3*(z-1) := by clear * - ht h₅' hv hz;omega
  have hh' := h.modulus_square_high hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at hh'
  have h₀ := h.joint_duo_paid hz hs hf hh ho hc h₅ hd' hi hj
  rw [←quot] at h₀
  have h₁ := h.joint_jump_binary hz hd h₅ hq he
  have h₂ := h.joint_margin_half hz (h.joint_fold_support hz hs hf hh ho hc h₅) (by omega) ht
  have h₃ := joint_duo_square (positive (by omega)) hh' h₀
  have h₄ := joint_duo_cut h₁ h₂ (positive (by omega)) hh'.le h₃
  rw [show 6*x/2=3*x by omega] at h₄
  have h₆ := joint_duo_equation (by omega : 0<x) ha
  rw [hp] at h₆
  exact Nat.not_lt_of_ge (le_trans (Nat.mul_le_mul_left _ (term_mono hx))
    (le_trans h₆ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (term_mono hy))))) h₄

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_duo_strict
