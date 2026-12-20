import A211384Track22FiniteJointLossStrong
import A211384Track22FiniteGreedyOriginRecovery
import A211384Track22FiniteCornerDouble

/-!
# Both earlier greedy sources contribute to every pair of complementary prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_cover (hi : CornerIndex z i) (hr : r∈(z/i).primeFactors) :
    r∈z.primeFactors ∧ i∣z/r := by
  obtain ⟨hr',hd,_⟩ := Nat.mem_primeFactors.mp hr
  refine ⟨Nat.mem_primeFactors.mpr ⟨hr',Nat.dvd_trans hd (Nat.div_dvd_of_dvd hi.2.2),
    (Nat.zero_lt_of_lt hi.2.1).ne'⟩,?_⟩
  obtain ⟨j,hj⟩ := hd
  have hl : z=r*(j*i) := by rw [←Nat.mul_assoc,←hj,Nat.div_mul_cancel hi.2.2]
  rw [hl,Nat.mul_div_cancel_left _ hr'.pos]
  exact Nat.dvd_mul_left ..

theorem joint_cover_cell (hp : 0<p) (hq : 0<q)
    (hi : CornerIndex z i) (hj : CornerIndex z j)
    (hr : r∈(z/i).primeFactors) (hs : s∈(z/j).primeFactors) :
    cornerRaw p q z i j∣jointCell p q z r s := by
  obtain ⟨hr',ha⟩ := joint_cover hi hr
  obtain ⟨hs',hb⟩ := joint_cover hj hs
  exact corner_restrict (Nat.mul_pos (positive (Nat.mul_pos hp hi.1))
    (positive (Nat.mul_pos hq hj.1))) (Nat.mul_pos
      (positive (Nat.mul_pos hp (tie_mass_div hr').1))
      (positive (Nat.mul_pos hq (tie_mass_div hs').1))) (Nat.mul_dvd_mul
      (divides (Nat.mul_dvd_mul_left _ ha)) (divides (Nat.mul_dvd_mul_left _ hb))) (Nat.dvd_refl _)

theorem joint_cover_net (hp : 0<p) (hq : 0<q)
    (hi : CornerIndex z i) (hj : CornerIndex z j)
    (hr : r∈(z/i).primeFactors) (hs : s∈(z/j).primeFactors) (hc : b∣c) :
    originJoint p q z c i j∣jointNet p q z b r s := by
  have ht := joint_cell_pos hp hq (joint_cover hi hr).1 (joint_cover hj hs).1
  have hv := joint_cover_cell hp hq hi hj hr hs
  exact Nat.dvd_trans (Nat.gcd_dvd_left ..)
    (corner_restrict (Nat.pos_of_dvd_of_pos hv ht) ht hv hc)

theorem joint_extra (hp : 0<p) (hq : 0<q) (hr : r∈z.primeFactors)
    (hs : s∈z.primeFactors) (ha : jointFar p z∣c)
    (he : ¬jointCell p q z r s∣c) : r∈jointFront p z := by
  by_contra! hh
  exact he (Nat.dvd_trans (joint_cell_dvd hp hq hr hs) (Nat.dvd_trans (residual_dvd ..)
    (Nat.dvd_trans (joint_escape hp hr hh) ha)))

end A211384Rounding
#print axioms A211384Rounding.joint_cover
#print axioms A211384Rounding.joint_cover_cell
#print axioms A211384Rounding.joint_cover_net
#print axioms A211384Rounding.joint_extra
