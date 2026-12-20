import A211384Track22FiniteCofaceTailForce

/-!
# A common greedy power and the full remaining factor in every witnessing cell
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TailException (p q z k d : Nat) :=
  ∃ r∈z.primeFactors, r≠p ∧ r^k<z ∧ ∃ v, tailWeight z r<v ∧ v∣spanRisePart p z r ∧
    v∣tailDebt p q z (Nat.lcmUpto (tailGoal z)) d ∧
    ∀ t, IsPrime t → t∣v → ∃ s∈tailFront q z,∃ i j u,
      CornerIndex z i ∧ CornerIndex z j ∧ i∣z/r ∧ j∣z/s ∧
      tailGoal z<t^u ∧ t^u∣multiplier (p*i) ∧ t^u∣multiplier (q*j) ∧
      (t^u∣multiplier (p*q*z) ∨ t^u∣lossDiv p q z) ∧
      fullPart v t∣residual (cornerRaw p q z i j) d

theorem tail_pair_witness {l e : Finset Nat}
    (hp : 0<p) (hq : 0<q) (hz : 0<z) (hd : 0<d) (ht : IsPrime t)
    (h : TailPair p q z (Nat.lcmUpto (tailGoal z)) d r t l e)
    (hv : v∣tailDebt p q z (Nat.lcmUpto (tailGoal z)) d) (he : e⊆tailFront q z) :
    ∃ s∈tailFront q z,∃ i j u,
      CornerIndex z i ∧ CornerIndex z j ∧ i∣z/r ∧ j∣z/s ∧
      tailGoal z<t^u ∧ t^u∣multiplier (p*i) ∧ t^u∣multiplier (q*j) ∧
      (t^u∣multiplier (p*q*z) ∨ t^u∣lossDiv p q z) ∧
      fullPart v t∣residual (cornerRaw p q z i j) d := by
  obtain ⟨_,s,hs,i,j,hi,hj,_,hw,htop,hh⟩ := h
  have hu := tail_debt_pos (d:=d) (b:=Nat.lcmUpto (tailGoal z)) hp hq hz
  have ha := joint_value_dvd (Nat.pos_of_dvd_of_pos hv hu) hu hv t
  have hr := Nat.pos_of_dvd_of_pos (corner_raw_need hp hq hz hi.1 hj.1) (requirement_pos hp hq hz)
  rw [joint_origin_exact hp hq hz hi.1.1 hj.1.1] at hw
  have h₁ := Nat.dvd_trans hw (Nat.gcd_dvd_right ..)
  refine ⟨s,he hs,i,j,_,hi.1,hj.1,hi.2.1,hj.2.1,?_,Nat.dvd_trans h₁ (Nat.gcd_dvd_left ..),
    Nat.dvd_trans h₁ (Nat.gcd_dvd_right ..),htop,?_⟩
  · apply Nat.lt_of_not_ge
    intro hc
    have hd' := tie_lcm_dvd (Nat.pow_pos (Nat.zero_lt_of_lt ht.large)) hc
    rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization (Nat.lcmUpto_pos _).ne'] at hd'
    omega
  rw [fullPart,(prime_iff.mp ht).pow_dvd_iff_le_factorization
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) hr).ne',joint_value_residual hr hd]
  omega

end A211384Rounding
#print axioms A211384Rounding.tail_pair_witness
