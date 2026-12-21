import A211384Track22CofaceMirrorCommon
import A211384Track22FiniteCofaceMirrorDescent
import A211384Track22FiniteJointLossStages

/-!
# Exact gcd charges survive combining a whole family of rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem mirror_side_gcd (hp : 0<p) (hr : 0<r) (hx : 0<x) :
    riseSideCost p p (r*x) x∣G p r (p*x)^2 := by
  have ht : riseSideCost p p (r*x) x∣Q p (p*x) :=
    Nat.dvd_trans (Nat.gcd_dvd_left ..) (residual_dvd ..)
  have hv : riseSideCost p p (r*x) x∣Q r (p*x)^2 := by
    rw [riseSideCost,Nat.mul_div_cancel _ hx,Nat.pow_two]
    exact Nat.dvd_trans (Nat.gcd_dvd_right ..) (residual_dvd ..)
  exact joint_gcd_power (q_pos hp (Nat.mul_pos hp hx)) (q_pos hr (Nat.mul_pos hp hx))
    (Nat.dvd_trans ht (dvd_pow_self _ (by decide : (2:Nat)≠0))) hv

variable {l : Finset Nat} {f : Nat → Nat}

theorem mirror_lcm_gcd (hx : 0<x) (hd : 0<d) (hf : ∀ i∈l,0<f i)
    (hh : ∀ i∈l,Nat.gcd x (f i)∣d) :
    Nat.gcd x (l.lcm f)∣d := by
  have hv : 0<l.lcm f := by
    apply Nat.pos_of_ne_zero
    rw [Finset.lcm_ne_zero_iff]
    exact fun _ hi=>(hf _ hi).ne'
  apply (Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left _ hx).ne' hd.ne').mp
  intro t
  rw [Nat.factorization_gcd hx.ne' hv.ne',Finsupp.inf_apply]
  by_contra! ha
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ha
  apply Nat.not_le_of_gt h₂
  apply origin_value_bound hf
  intro i hi
  have hu := joint_value_dvd (Nat.gcd_pos_of_pos_left _ hx) hd (hh i hi) t
  rw [Nat.factorization_gcd hx.ne' (hf i hi).ne',Finsupp.inf_apply] at hu
  omega

end A211384Rounding
#print axioms A211384Rounding.mirror_side_gcd
#print axioms A211384Rounding.mirror_lcm_gcd
