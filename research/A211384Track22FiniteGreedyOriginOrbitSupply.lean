import A211384Track22FiniteGreedyOriginOrbitLift

/-!
# A large lower edge loss persists at every multiple of an earlier greedy charge
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginOrbitRung (p i j u t w : Nat) :=
  0<u ∧ u∣j ∧ ¬u∣i ∧ t^w∣multiplier (p*u) ∧
    t^w∣originOrbitQuot p i u ∧ ∀ k,u∣k → k∣j → t^w∣lossDiv p p k

theorem origin_orbit_rung (hp : IsPrime p) (hi : 0< i) (hj : CornerIndex z j)
    (ht : IsPrime t) (hw : 0<w)
    (hq : 2*originOrbitSlack z w < (originOrbitQuot p i j).factorization t)
    (hl : 2*originOrbitSlack z w < (lossDiv p p j).factorization t) :
    ∃ u,OriginOrbitRung p i j u t w := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have h₂ := Nat.mul_pos hp' hp'
  let A := (a j).factorization t
  let B := (a (p*j)).factorization t
  let C := (a (p*p*j)).factorization t
  let X := (a (p*i)).factorization t
  let L := (j.log2+1)*(w-1)
  let R := B-L-1
  have hh : L+(w-1)≤originOrbitSlack z w := by
    rw [originOrbitSlack,←Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by have := tie_log_drop hj.1 hj.2.1 hj.2.2; omega)
  have hc : B≤C := joint_value_dvd (positive (Nat.mul_pos hp' hj.1))
    (positive (Nat.mul_pos h₂ hj.1)) (divides (by rw [Nat.mul_assoc];exact Nat.dvd_mul_left ..)) t
  rw [origin_loss_value hp' hj.1] at hl
  rw [originOrbitQuot,joint_value_residual (positive (Nat.mul_pos hp' hj.1))
    (positive (Nat.mul_pos hp' hi))] at hq
  change _<B+B-(C+A) at hl
  change _<B-X at hq
  obtain ⟨u,hu,hd,hh',hm⟩ := origin_raised_supply hp hj.1 t R (w-1)
    (by change A≤B-L-1;omega) (by change B-L-1+L<B;omega)
  have hu' := Nat.mul_pos hp' hu
  change B-L-1<_ at hh'
  refine ⟨u,hu,hd,?_,?_,?_,?_⟩
  · intro hd'
    have hv : (a (p*u)).factorization t≤X := joint_value_dvd (positive hu')
      (positive (Nat.mul_pos hp' hi)) (divides (Nat.mul_dvd_mul_left _ hd')) t
    omega
  · apply ((prime_iff.mp ht).pow_dvd_iff_le_factorization (mul_pos_of_step hu').ne').mpr
    omega
  · apply ((prime_iff.mp ht).pow_dvd_iff_le_factorization (origin_orbit_quot_pos hp' hu i).ne').mpr
    rw [originOrbitQuot,joint_value_residual (positive hu') (positive (Nat.mul_pos hp' hi))]
    change _≤_-X
    omega
  intro k hk hd'
  have hk' := Nat.pos_of_dvd_of_pos hd' hj.1
  have ha : (a k).factorization t≤A := joint_value_dvd (positive hk') (positive hj.1) (divides hd') t
  have hb := joint_value_dvd (positive hu') (positive (Nat.mul_pos hp' hk'))
    (divides (Nat.mul_dvd_mul_left _ hk)) t
  have hc' : (a (p*p*k)).factorization t≤C := joint_value_dvd
    (positive (Nat.mul_pos h₂ hk')) (positive (Nat.mul_pos h₂ hj.1))
    (divides (Nat.mul_dvd_mul_left _ hd')) t
  apply ((prime_iff.mp ht).pow_dvd_iff_le_factorization (loss_pos hp' hk').ne').mpr
  rw [origin_loss_value hp' hk']
  omega

end A211384Rounding
#print axioms A211384Rounding.origin_orbit_rung
