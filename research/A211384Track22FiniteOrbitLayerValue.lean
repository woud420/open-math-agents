import A211384Track22FiniteOrbitLayerMinimal
import A211384Track22FiniteJointLossLift

/-!
# The first divisor crossing a valuation threshold contributes a fresh prime power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_layer_value (hq : IsPrime q) (hx : 0<x) (hd : a x∣d)
    (hh : 0<d) (ht : IsPrime t) (hk : d.factorization t ≤ k)
    (he : k < (a (q*x)).factorization t) :
    ∃ u, 0<u ∧ u∣x ∧ k < (a (q*u)).factorization t ∧
      (modulus (q*u)).factorization t ≤ k ∧
      (a (q*u)).factorization t ≤ k+(originPiece q d u).factorization t ∧
      ∀ j, 0<j → j<u → j∣u → (a (q*j)).factorization t ≤ k := by
  classical
  have h₀ : ∃ u, 0<u ∧ u∣x ∧ k < (a (q*u)).factorization t := ⟨x,hx,Nat.dvd_refl _,he⟩
  let u := Nat.find h₀
  obtain ⟨hu,hv,hi⟩ := Nat.find_spec h₀
  have hm : ∀ j, 0<j → j<u → j∣u → (a (q*j)).factorization t ≤ k := by
    intro j hj hl hf
    exact le_of_not_gt fun hf' => Nat.find_min h₀ hl ⟨hj,Nat.dvd_trans hf hv,hf'⟩
  have hp := Nat.zero_lt_of_lt hq.large
  have hj := Nat.mul_pos hp (show 0<u from hu)
  have hw : (modulus (q*u)).factorization t ≤ k := by
    obtain ⟨w,hw,hl,hf⟩ := joint_value_cut (positive hj) ht k
    apply le_trans _ hl
    apply joint_value_dvd (modulus_pos _) hw
    apply tie_fund_mod hq hu
    · exact hf _ (positive hu) (divides (Nat.dvd_mul_left ..)) (le_trans
        (joint_value_dvd (positive hu) hh (Nat.dvd_trans (divides hv) hd) t) hk)
    intro j hj' hl' hf'
    exact hf _ (positive (Nat.mul_pos hp hj')) (divides (Nat.mul_dvd_mul_left _ hf'))
      (hm _ hj' hl' hf')
  refine ⟨u,hu,hv,hi,hw,?_,hm⟩
  have ha := joint_value_mul (mul_pos_of_step hj) (modulus_pos (q*u)) t
  rw [multiplier_eq hj] at ha
  rw [originPiece,Nat.factorization_gcd
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) (positive hj)).ne' (mul_pos_of_step hj).ne',
    Finsupp.inf_apply,joint_value_residual (positive hj) hh]
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_layer_value
