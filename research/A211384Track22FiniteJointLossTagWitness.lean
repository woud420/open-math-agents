import A211384Track22FiniteJointLossTag

/-!
# A large greedy step in a private deletion row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def JointTagPrivate (p q z b d r t k : Nat) (l : Finset Nat) :=
  IsPrime t ∧ 0<k ∧ t^k∣jointTag p q z b d r ∧
  ¬t^k∣(l.erase r).lcm (jointTag p q z b d)

theorem JointTagPrivate.different {t' k' : Nat}
    (h : JointTagPrivate p q z b d r t k l)
    (h' : JointTagPrivate p q z b d s t' k' l)
    (hr : r∈l) (hs : s∈l) (hne : r≠s) : t≠t' := by
  rintro rfl
  rcases le_total k k' with h₁|h₁
  · exact h.2.2.2 (Nat.dvd_trans (Nat.pow_dvd_pow _ h₁) (Nat.dvd_trans h'.2.2.1
      (Finset.dvd_lcm (Finset.mem_erase.mpr ⟨Ne.symm hne,hs⟩))))
  exact h'.2.2.2 (Nat.dvd_trans (Nat.pow_dvd_pow _ h₁) (Nat.dvd_trans h.2.2.1
    (Finset.dvd_lcm (Finset.mem_erase.mpr ⟨hne,hr⟩))))

theorem JointTagPrivate.witness
    (h : JointTagPrivate p q z b d r t k l)
    (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z) (hb : 0<b) (hd : 0<d)
    (hl : l⊆z.primeFactors.erase p) (hr : r∈l) :
    ∃ i, CornerIndex z i ∧ i∣z/r ∧ (∀ s∈l,s≠r → ¬i∣z/s) ∧
      b.factorization t<(multiplier (p*i)).factorization t ∧
      k+d.factorization t+b.factorization t≤jointVal p q z t i := by
  obtain ⟨ht,hk,hd',he⟩ := h
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hK := pitch_pos hp.large (Nat.mul_pos hq' hz)
  have ha := (Finset.mem_erase.mp (hl hr)).2
  obtain ⟨hm,hb'⟩ := tie_mass_div ha
  have hv := origin_damped_pos (B:=b) (z:=z) hp' hm
  have hh := ((prime_iff.mp ht).pow_dvd_iff_le_factorization
    (joint_tag_pos hp' ha).ne').mp hd'
  rw [jointTag,joint_value_residual hv (Nat.mul_pos hK hd)] at hh
  obtain ⟨i,hi,hi',hu,hv'⟩ := origin_scaled_witness hp' hm (show
    k+(K p (q*z)*d).factorization t-1<(originDamped p z b (z/r)).factorization t by omega)
  have hg := Nat.dvd_trans hi' (Nat.div_dvd_of_dvd (Nat.mem_primeFactors.mp ha).2.1)
  refine ⟨i,⟨hi,lt_of_le_of_lt (Nat.le_of_dvd hm hi') hb',hg⟩,hi',?_,
    origin_scaled_step hp hz hb hi hg hv' hu,?_⟩
  · intro s hs hn hh'
    have hj := (tie_mass_div (Finset.mem_erase.mp (hl hs)).2).1
    have h₁ : originScaled p z b i∣originDamped p z b (z/s) :=
      Finset.dvd_lcm (f:=originScaled p z b) (Nat.mem_divisors.mpr ⟨hh',hj.ne'⟩)
    apply he
    apply Nat.dvd_trans _ (Finset.dvd_lcm (f:=jointTag p q z b d)
      (Finset.mem_erase.mpr ⟨hn,hs⟩))
    have h₂ := joint_value_dvd (origin_scaled_pos hp' hi) (origin_damped_pos hp' hj) h₁ t
    rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization (joint_tag_pos hp'
      (Finset.mem_erase.mp (hl hs)).2).ne',jointTag,
      joint_value_residual (origin_damped_pos hp' hj) (Nat.mul_pos hK hd)]
    omega
  rw [origin_scaled_value hp' hi hz hb,joint_value_mul hK hd] at hu
  rw [jointVal,joint_value_residual (positive (Nat.mul_pos hp' hi)) (joint_base_pos hp.large hq' hz),
    jointFoot,joint_value_mul hK (positive hz)]
  have := Nat.le_mul_of_pos_left (b.factorization t) (show 0< i.log2+1 by omega)
  omega

end A211384Rounding
#print axioms A211384Rounding.JointTagPrivate.different
#print axioms A211384Rounding.JointTagPrivate.witness
