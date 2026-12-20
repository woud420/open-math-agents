import A211384Track22FiniteCofaceTailHit

/-!
# Full exponent recovery and simultaneous powers at two greedy steps
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem TailHit.grid (h : TailHit p q z b d t i r) (h' : TailHit q p z b d t j s)
    (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z) (hb : 0<b) (hd : 0<d)
    (ht : t∈(tailDebt p q z b d).primeFactors) :
    (tailDebt p q z b d).factorization t+d.factorization t+3*b.factorization t≤
      (cornerRaw p q z i j).factorization t := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hu := h.2.2.2
  have hv := h'.2.2.2
  rw [tail_debt_swap q p] at hv
  obtain ⟨ht',ht'',hn⟩ := Nat.mem_primeFactors.mp ht
  have hk := (ht'.dvd_iff_one_le_factorization hn).mp ht''
  rw [joint_val_grid hp hq hz h.1 h'.1 (by omega) (by omega)]
  have he := tail_bill_pair (z:=z) hp' hq' hb hd t
  have hf : (tailDebt p q z b d).factorization t=(requirement p q z).factorization t-
      (tailBill p q z b d).factorization t :=
    joint_value_residual (requirement_pos hp' hq' hz) (tail_bill_pos hp' hq' hb hd) _
  omega

theorem TailHit.cell (h : TailHit p q z b d t i r) (h' : TailHit q p z b d t j s)
    (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z) (hb : 0<b) (hd : 0<d)
    (ht : t∈(tailDebt p q z b d).primeFactors) :
    t^(b.factorization t+1)∣originJoint p q z d i j ∧
    (t^(b.factorization t+1)∣multiplier (p*q*z) ∨ t^(b.factorization t+1)∣lossDiv p q z) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hw := h.grid h' hp hq hz hb hd ht
  obtain ⟨ht',ht'',hn⟩ := Nat.mem_primeFactors.mp ht
  have hk := (ht'.dvd_iff_one_le_factorization hn).mp ht''
  have hv := corner_raw_need hp' hq' hz h.1 h'.1
  have hr := requirement_pos hp' hq' hz
  have hx := Nat.pos_of_dvd_of_pos hv hr
  have hu := joint_value_dvd hx hr hv t
  refine ⟨?_,joint_tag_top hp' hq' hz (prime_iff.mpr ht') (by omega)⟩
  rw [joint_origin_exact hp' hq' hz h.1.1 h'.1.1]
  apply Nat.dvd_gcd
  · rw [ht'.pow_dvd_iff_le_factorization (Nat.pos_of_dvd_of_pos (residual_dvd ..) hx).ne',
      joint_value_residual hx hd]
    omega
  exact Nat.dvd_gcd ((ht'.pow_dvd_iff_le_factorization
    (mul_pos_of_step (Nat.mul_pos hp' h.1.1)).ne').mpr h.2.2.1)
    ((ht'.pow_dvd_iff_le_factorization
      (mul_pos_of_step (Nat.mul_pos hq' h'.1.1)).ne').mpr h'.2.2.1)

end A211384Rounding
#print axioms A211384Rounding.TailHit.grid
#print axioms A211384Rounding.TailHit.cell
