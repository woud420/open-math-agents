import A211384SuperTripleChainBound

/-!
# A gcd interpretation of the earlier triple comparisons

The denominator left after reducing the T-ratio divides the
product of three gcds. This works for composite bases too.
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}
namespace Uniform
namespace Sampling

def shared (x y : ℕ) := (Q 2 x).gcd (Q y x)
def leftOver (x y : ℕ) := Q 2 x / shared x y
def both (x y : ℕ) := (leftOver x y).gcd (leftOver y x)
def joint (x y : ℕ) := (leftOver x y).lcm (leftOver y x)

theorem shared_pos (hx : 0<x) : 0<shared x y :=
  Nat.gcd_pos_of_pos_left _ (qpos (by decide) hx)

theorem leftOver_mul (x y : ℕ) : shared x y * leftOver x y = Q 2 x :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)

theorem leftOver_dvd (x y : ℕ) : leftOver x y ∣ Q 2 x :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)

theorem leftOver_pos (hx : 0<x) : 0<leftOver x y :=
  Nat.pos_of_mul_pos_left ((leftOver_mul x y).trans_gt (qpos (by decide) hx))

theorem reduced_iff (hx : 0<x) :
    leftOver x y ∣ N ↔ a (2*x) ∣ N*a (x*y) := by
  rw [mul_comm x y,←mul_Q 2 x,←mul_Q y x,←mul_assoc,mul_dvd_mul_iff_right (apos hx).ne']
  constructor
  · intro h
    rw [←leftOver_mul x y,mul_comm (shared x y)]
    exact Nat.mul_dvd_mul h (Nat.gcd_dvd_right ..)
  intro h
  have hg : 0<(Q 2 x).gcd (Q y x) := shared_pos hx
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_right hg
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left ..),mul_assoc,
    Nat.div_mul_cancel (Nat.gcd_dvd_right ..)]
  exact h

theorem joint_iff (hx : 0<x) (hy : 0<y) :
    joint x y ∣ N ↔ a (2*x) ∣ N*a (x*y) ∧ a (2*y) ∣ N*a (x*y) := by
  rw [joint,Nat.lcm_dvd_iff,reduced_iff hx,reduced_iff hy,mul_comm y x]

theorem joint_dvd (hx : 0<x) (hy : 0<y) : joint x y ∣ Q 2 (x*y) := by
  rw [joint_iff hx hy,mul_Q,←mul_assoc]
  exact ⟨term_dvd (dvd_mul_right ..),term_dvd (by rw [mul_right_comm];exact dvd_mul_right ..)⟩

theorem joint_dvd_M (hx : 1<x) (hy : 1<y) : joint x y*a (x*y) ∣ M (2*x*y) := by
  have ht : a (x*y) ∣ M (2*x*y) := by
    apply Finset.dvd_lcm (f:=a)
    rw [mul_assoc]
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_left ..,by
      have := Nat.mul_pos (by omega : 0<x) (by omega : 0<y);omega⟩
  have hj : joint x y ∣ M (2*x*y)/a (x*y) := by
    rw [joint_iff (by omega : 0<x) (by omega : 0<y),Nat.div_mul_cancel ht]
    constructor
    · apply Finset.dvd_lcm (f:=a)
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right ..,by
        simpa using Nat.mul_lt_mul_of_pos_left hy (show 0<2*x by omega)⟩
    rw [mul_right_comm 2 x y]
    apply Finset.dvd_lcm (f:=a)
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right ..,by
      simpa using Nat.mul_lt_mul_of_pos_left hx (show 0<2*y by omega)⟩
  exact (Nat.mul_dvd_mul_right hj _).trans (dvd_of_eq (Nat.div_mul_cancel ht))

theorem joint_M (hx : x.Prime) (hy : y.Prime) : M (2*x*y)=joint x y*a (x*y) := by
  apply Nat.dvd_antisymm _ (joint_dvd_M hx.one_lt hy.one_lt)
  have h := (joint_iff (N:=joint x y) hx.pos hy.pos).mp (dvd_refl _)
  exact (maximal Nat.prime_two hx hy).trans
    (Nat.lcm_dvd h.1 (Nat.lcm_dvd h.2 (dvd_mul_left ..)))

theorem joint_identity (x y : ℕ) :
    shared x y*shared y x*both x y*joint x y = Q 2 x*Q 2 y := by
  rw [mul_assoc (shared x y*_),both,joint,Nat.gcd_mul_lcm,
    mul_mul_mul_comm,leftOver_mul,leftOver_mul]

theorem small_balance (hx : 0<x) (hy : 0<y) :
    ¬Balanced 2 x y B ↔ 3*B*(Q 2 (x*y)/joint x y) < shared x y*shared y x*both x y := by
  have hj : 0<joint x y := Nat.lcm_pos (leftOver_pos hx) (leftOver_pos hy)
  unfold Balanced pairs singles
  rw [not_le]
  conv_rhs =>
    rw [←Nat.mul_lt_mul_right hj,mul_assoc (3*B),
      Nat.div_mul_cancel (joint_dvd hx hy),joint_identity]
  conv_rhs =>
    rw [←Nat.mul_lt_mul_right (Nat.mul_pos (Nat.mul_pos (apos hx) (apos hy))
      (apos (Nat.mul_pos hx hy)))]
  rw [←mul_Q 2 x,←mul_Q 2 y,mul_assoc 2 x y,←mul_Q 2 (x*y),show a 2=3 by decide]
  ring_nf

theorem joint_dvd_multiplier (hx : 1<x) (hy : 1<y) :
    a (2*x*y)/M (2*x*y) ∣ Q 2 (x*y)/joint x y := by
  have hm : M (2*x*y) ∣ a (2*x*y) := Finset.lcm_dvd fun d hd =>
    term_dvd (Nat.mem_properDivisors.mp hd).1
  rw [Q,Nat.div_div_eq_div_mul,←mul_assoc 2 x y,mul_comm (a (x*y))]
  exact Nat.div_dvd_div_left hm (joint_dvd_M hx hy)

theorem joint_multiplier (hx : x.Prime) (hy : y.Prime) :
    a (2*x*y)/M (2*x*y) = Q 2 (x*y)/joint x y := by
  rw [Q,Nat.div_div_eq_div_mul,←mul_assoc 2 x y,mul_comm (a (x*y)),joint_M hx hy]

def deficit (x y : ℕ) := shared x y*shared y x*both x y

theorem deficit_pos (hx : 0<x) (hy : 0<y) : 0<deficit x y :=
  Nat.mul_pos (Nat.mul_pos (shared_pos hx) (shared_pos hy))
    (Nat.gcd_pos_of_pos_left _ (leftOver_pos hx))

theorem deficit_cost (hq : q.Prime) (hr : r.Prime)
    (ha : a (4*(q*r)) ≤ G*M (2*q*r)) :
    a (4*(q*r))*deficit q r ≤ G*(Q 2 q*Q 2 r*a (q*r)) := by
  rw [joint_M hq hr] at ha
  apply (Nat.mul_le_mul_right _ ha).trans_eq
  unfold deficit
  rw [←joint_identity]
  ring

theorem quotient_pos (hx : 0<x) (hy : 0<y) : 0<Q 2 (x*y)/joint x y :=
  Nat.div_pos (Nat.le_of_dvd (qpos (by decide) (Nat.mul_pos hx hy)) (joint_dvd hx hy))
    (Nat.lcm_pos (leftOver_pos hx) (leftOver_pos hy))

theorem multiplier_lt (hx : 1<x) (hy : 1<y) (h : ¬Balanced 2 x y B) :
    3*B*(a (2*x*y)/M (2*x*y)) < deficit x y := by
  have hx₀ : 0<x := by omega
  have hy₀ : 0<y := by omega
  exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd (quotient_pos hx₀ hy₀)
    (joint_dvd_multiplier hx hy))).trans_lt ((small_balance hx₀ hy₀).mp h)

end Sampling
end Uniform
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Sampling.small_balance
#print axioms SuperGrowth.Triple.Uniform.Sampling.joint_dvd_multiplier
#print axioms SuperGrowth.Triple.Uniform.Sampling.joint_M
#print axioms SuperGrowth.Triple.Uniform.Sampling.joint_multiplier
