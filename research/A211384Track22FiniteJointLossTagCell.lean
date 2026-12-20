import A211384Track22FiniteJointLossTagHit

/-!
# A single power in the private multiplier, the opposite multiplier and the reduced cell
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_tag_top (hp : 0<p) (hq : 0<q) (hz : 0<z) (ht : IsPrime t)
    (hh : 2*k<(requirement p q z).factorization t) :
    t^(k+1)∣multiplier (p*q*z) ∨ t^(k+1)∣lossDiv p q z := by
  have hr := requirement_pos hp hq hz
  have hm := mul_pos_of_step (Nat.mul_pos (Nat.mul_pos hp hq) hz)
  have hd : 0<lossDiv p q z := by
    rw [need_greedy hp hq hz]
    exact Nat.pos_of_dvd_of_pos (residual_dvd ..) hr
  have he : requirement p q z∣lossDiv p q z*multiplier (p*q*z) := by
    rw [need_greedy hp hq hz]
    exact (residual_spec hr).mp (Nat.dvd_refl _)
  have hv := joint_value_dvd hr (Nat.mul_pos hd hm) he t
  rw [joint_value_mul hd hm] at hv
  rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization hm.ne',
    (prime_iff.mp ht).pow_dvd_iff_le_factorization hd.ne']
  omega

def jointTagBase (z b d : Nat) := d*b^(z.log2+1)

def JointTagCell (p q z d r t u : Nat) (l : Finset Nat) :=
  ∃ i j, CornerIndex z i ∧ CornerIndex z j ∧
    i∣z/r ∧ (∀ s∈l,s≠r → ¬i∣z/s) ∧
    t^u∣multiplier (p*i) ∧ t^u∣multiplier (q*j) ∧
    t^u∣residual (cornerRaw p q z i j) d ∧
    (t^u∣multiplier (p*q*z) ∨ t^u∣lossDiv p q z)

theorem JointTagPrivate.cell {l : Finset Nat}
    (h : JointTagPrivate p q z b (jointTagBase z b d) r t k l)
    (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (q*z)=modulus (q*z)) (hb : 0<b) (hd : 0<d)
    (hl : l⊆z.primeFactors.erase p) (hr : r∈l) :
    JointTagCell p q z d r t (b.factorization t+1) l := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  obtain ⟨i,hi,hi',he,hu,hh⟩ := h.witness hp hq hz hb (Nat.mul_pos hd (Nat.pow_pos hb)) hl hr
  have ht := h.1
  have hk := h.2.1
  rw [jointTagBase,joint_value_mul hd (Nat.pow_pos hb),joint_value_pow,Nat.add_mul,Nat.one_mul] at hh
  obtain ⟨j,hj,hv,h₁⟩ := joint_tag_join hp hq hz ha hb ht hi
    (show d.factorization t+z.log2*b.factorization t<jointVal p q z t i by omega)
  have h₂ := joint_val_le hp hq hz hi (t:=t)
  have h₃ := Nat.pos_of_dvd_of_pos (corner_raw_need hp' hq' hz hi hj) (requirement_pos hp' hq' hz)
  refine ⟨i,j,hi,hj,hi',he,?_,?_,?_,joint_tag_top hp' hq' hz ht (by omega)⟩
  · exact ((prime_iff.mp ht).pow_dvd_iff_le_factorization (mul_pos_of_step
      (Nat.mul_pos hp' hi.1)).ne').mpr hu
  · exact ((prime_iff.mp ht).pow_dvd_iff_le_factorization (mul_pos_of_step
      (Nat.mul_pos hq' hj.1)).ne').mpr hv
  rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization (Nat.pos_of_dvd_of_pos
    (residual_dvd ..) h₃).ne',joint_value_residual h₃ hd]
  omega

end A211384Rounding
#print axioms A211384Rounding.joint_tag_top
#print axioms A211384Rounding.JointTagPrivate.cell
