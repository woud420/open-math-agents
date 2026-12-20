import A211384Track22FiniteGreedyOriginIndependence
import A211384Track22FiniteJointLossUsual

/-!
# Exponential gain per row and uniform control on the cost of tracing the prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_family_count (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z))
    (hd : 0<d) (hk : 0<k) (hm : 0<m)
    (hh : m*k^(primeRows z).card*cornerNum p q z<residual (requirement p q z) d) :
    ∃ l, OriginFamily p q z d k m l := by
  let P := fun n=>∃ l : Finset Nat,l⊆primeRows z ∧ l.card=n ∧
    m*k^l.card*riseFloor p q z l<originFloor p q z d l
  have hv : ∃ n,P n := by
    refine ⟨_,primeRows z,Finset.Subset.refl _,rfl,?_⟩
    rw [origin_floor_eq hp hq hz ha hb hd]
    apply lt_of_le_of_lt _ hh
    exact Nat.mul_le_mul (Nat.le_refl _) (Nat.le_of_dvd (corner_num_pos hz)
        (rise_floor_dvd (Nat.zero_lt_of_lt hp.large) (Nat.zero_lt_of_lt hq.large) hz
          (fun _ hi=>((prime_rows_iff hz).mp hi).1)))
  obtain ⟨_,⟨l,hl,rfl,hv⟩,he⟩ := least_of_exists hv
  exact ⟨l,hl,hm,hk,hv,fun e hu=>Nat.le_of_not_lt fun hh=>he _ (Finset.card_lt_card hu)
    ⟨e,Finset.Subset.trans hu.1 hl,rfl,hh⟩⟩


def originRate (z : Nat) := 2^(jointLog z/100000)
def originRateCut (z : Nat) := jointLog z/(1000000*jointBits z)

theorem origin_row_count (hz : 1<z) (hh : 40≤jointBits z) :
    jointBits z*(primeRows z).card≤30*jointLog z := by
  have hz' := Nat.zero_lt_of_lt hz
  have hv : (primeRows z).card≤z.primeFactors.card := by
    apply Finset.card_le_card_of_injOn (fun i=>z/i)
    · exact fun i hi=>((prime_rows_iff hz').mp hi).joint.1
    intro i hi j hj he
    rw [←((prime_rows_iff hz').mp hi).joint.2,←((prime_rows_iff hz').mp hj).joint.2]
    exact congrArg (fun t=>z/t) he
  have hg := Nat.mul_le_mul_left (jointBits z)
    (le_trans hv (le_trans (span_length_count z) (span_length_bound hz).2))
  rw [Nat.mul_left_comm] at hg
  exact le_trans hg (le_trans (Nat.mul_le_mul_left 2 (joint_width hz hh))
    (Nat.le_of_eq (by ring)))

theorem origin_scale_limits (hz : 1<z) (hh : 72≤jointBits z) :
    3≤originRateCut z ∧ Nat.lcmUpto (originRateCut z)≤originRate z := by
  obtain ⟨h₁,h₂,_,_⟩ := joint_bits_lower hz (by omega)
  constructor
  · apply (Nat.le_div_iff_mul_le (by omega : 0<1000000*jointBits z)).mpr
    have h₃ : jointBits z≤2^(jointBits z/2) :=
      le_trans (le_trans (Nat.le_succ _) (Nat.le_self_pow (by decide : 2≠0) _))
        (joint_bits_square (by omega))
    apply le_trans _ h₂
    have h₄ := Nat.mul_le_mul (by decide : 3000000≤2^22) h₃
    rw [←Nat.pow_add] at h₄
    exact le_trans (by rw [←Nat.mul_assoc]) (le_trans h₄
      (Nat.pow_le_pow_right (by decide) (by omega)))
  apply le_trans (tie_lcm_limit _)
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le (by decide : 0<100000)).mpr
  have h := Nat.div_mul_le_self (jointLog z) (1000000*jointBits z)
  rw [Nat.mul_right_comm,Nat.mul_comm (10*100000),originRateCut]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _
    (by omega : 0<jointBits z))) h

end A211384Rounding
#print axioms A211384Rounding.origin_family_count
#print axioms A211384Rounding.origin_row_count
#print axioms A211384Rounding.origin_scale_limits
