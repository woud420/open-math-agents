import A211384Track22FiniteJointLossTwin
import A211384Track22FiniteCofaceMerge

/-!
# The gcd at the two upper deletions pays at least the doubled common base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_twin_pair (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hc : ¬Nat.Prime z)
    (hb : b∣Q 2 z) (ht : b.primeFactors.card≤2) (hy : a (z-1)<6*b) :
    ∃ x,z=15*x ∧ b∣residual (Nat.lcm (a (10*x)) (a (6*x))) (a z) := by
  have hp : ReturnRough 2 z 1 := by
    intro r hr hn
    have := (Nat.mem_primeFactors.mp hr).1.two_le
    simpa using (show 2<r by omega)
  obtain ⟨r,hr,t,hh,hl,he,hu,hb⟩ := h.joint_pair_lcm hz hc hs hf hp hb ht hy
  obtain ⟨rfl,rfl⟩ := return_edge_binary (prime_iff.mpr (Nat.mem_primeFactors.mp hr).1)
    (prime_iff.mpr (Nat.mem_primeFactors.mp hh).1) hl he hu
  have := (Nat.mem_primeFactors.mp hr).2.1
  have := (Nat.mem_primeFactors.mp hh).2.1
  refine ⟨z/15,by omega,?_⟩
  rw [face_merge_lcm (positive (by omega)) (positive (by omega)),
    show 10*(z/15)=2*(z/3) by omega,show 6*(z/15)=2*(z/5) by omega]
  exact hb


theorem joint_twin_price (hx : 0<x)
    (hb : b∣residual (Nat.lcm (a (10*x)) (a (6*x))) (a (15*x)))
    (hy : a (15*x-1)<6*b) :
    a (2*x)*L 3 5 x<6*a (6*x) := by
  let u := a (10*x)
  let v := a (6*x)
  have hu : 0<u := positive (by omega)
  have hv : 0<v := positive (by omega)
  have he : L 3 5 x∣Nat.gcd (Nat.lcm u v) (a (15*x)) := by
    apply Nat.dvd_gcd
    · apply Nat.lcm_dvd
      · exact Nat.dvd_trans (divides (show 3*x∣6*x from ⟨2,by omega⟩)) (Nat.dvd_lcm_right ..)
      exact Nat.dvd_trans (divides (show 5*x∣10*x from ⟨2,by omega⟩)) (Nat.dvd_lcm_left ..)
    exact Nat.lcm_dvd (divides ⟨5,by omega⟩) (divides ⟨3,by omega⟩)
  have hh := Nat.mul_le_mul (Nat.le_of_dvd
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.lcm_pos hu hv)) hb)
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.lcm_pos hu hv)) he)
  change b*L 3 5 x≤residual (Nat.lcm u v) (a (15*x))*Nat.gcd (Nat.lcm u v) (a (15*x)) at hh
  rw [residual_mul] at hh
  have h₁ : a (2*x)∣Nat.gcd u v :=
    Nat.dvd_gcd (divides ⟨5,by omega⟩) (divides ⟨3,by omega⟩)
  have h₂ := Nat.mul_le_mul (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left v hu) h₁) hh
  rw [Nat.gcd_mul_lcm] at h₂
  have h₃ : u≤a (15*x-1) := term_mono (by omega)
  have h₄ := lt_of_le_of_lt h₃ hy
  have hb' : 0<b := Nat.pos_of_dvd_of_pos hb
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.lcm_pos hu hv))
  apply Nat.lt_of_mul_lt_mul_left (a:=b)
  rw [Nat.mul_left_comm,←Nat.mul_assoc b,Nat.mul_comm b 6]
  exact lt_of_le_of_lt h₂ (Nat.mul_lt_mul_of_pos_right h₄ hv)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_twin_pair
#print axioms A211384Rounding.joint_twin_price
