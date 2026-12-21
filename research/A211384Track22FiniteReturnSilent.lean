import A211384Track22FiniteReturnSlopeCheck
import A211384Track22FiniteJointLossConcentrate

/-!
# The tie has precisely one lost factor of two
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_tie_loss (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) :
    lossDiv 2 q z=2 ∧ requirement 2 q z=2 := by
  obtain ⟨_,_,_,hm,hh,_⟩ := (h.crossing (by omega)).exact_half hb hs hf (by omega) he
  have hq := h.pair.right.large
  have hp := q_pos (by decide : 0<2) (Nat.mul_pos (by omega : 0<q) (by omega : 0<z))
  have hl : lossDiv 2 q z=2 := by
    have hd := residual_mul (Q 2 z) (Q 2 (q*z))
    rw [hh,Nat.gcd_eq_right (Nat.dvd_mul_left ..)] at hd
    unfold lossDiv
    rw [hh]
    exact Nat.mul_right_cancel hp hd
  refine ⟨hl,?_⟩
  rw [need_greedy (by decide) (by omega) (by omega),hm] at hl
  have hu := residual_mul (requirement 2 q z) 1
  rw [hl,Nat.gcd_one_right,Nat.mul_one] at hu
  exact hu.symm

theorem Peak.return_silent (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z)
    (hh : ¬OriginRise 2 q z 2) :
    ∃ r s,r∈z.primeFactors ∧ s∈z.primeFactors ∧ r≠s ∧ r≠2 ∧ s≠q ∧
      JointSilent 2 (2*z) r ∧ JointSilent 2 (q*z) s ∧ 2∣jointBlockCell 2 q z r s := by
  have hu := (h.return_tie_loss (by omega) (by omega) hs hf he).2
  obtain ⟨_,r,s,hr,ht,h₁,h₂,h₃,h₄,h₅,h₆⟩ :=
    h.joint_block_pair hz hs hf twoPrime (by rw [hu]) hh
  rw [hu,Nat.prime_two.factorization_self,Nat.pow_one] at h₆
  exact ⟨r,s,hr,ht,h₁,h₂,h₃,h₄,h₅,h₆⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.return_tie_loss
#print axioms A211384Rounding.Peak.return_silent
