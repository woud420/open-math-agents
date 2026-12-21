import A211384Track22FiniteCofaceMirrorLayer

/-!
# An independent large divisor of every selected gain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem mirror_refund_pos (hp : 0<p) (hr : r∈tailFront p z) :
    0<mirrorRefund p z r l :=
  Nat.gcd_pos_of_pos_left _ (rise_num_pos hp hp (joint_index (Finset.mem_filter.mp hr).1).1)

theorem mirror_refund_route (hp : IsPrime p) (hl : l⊆tailFront p z) (hr : r∈l)
    (hm : ¬OriginAnyCollision p z b) :
    mirrorRefund p z r l∣mirrorLayer p z r l*mirrorAllowance b (p*p*z)^4 := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hi := (joint_index (Finset.mem_filter.mp (hl hr)).1).1
  have hx := rise_num_pos hp' hp' hi
  have ha := rise_cost_positive (z:=z) hp' hp' hi
  have hb : 0<(l.erase r).lcm (mirrorGain p z) := by
    apply Nat.pos_of_ne_zero
    rw [Finset.lcm_ne_zero_iff]
    exact fun _ hj=>(mirror_gain_pos hp' (hl (Finset.mem_erase.mp hj).2)).ne'
  have hv : 0<mirrorAllowance b (p*p*z) := Nat.pow_pos (Nat.lcmUpto_pos _)
  have he := mirror_layer_pos hp' hl hr
  apply (Nat.factorization_prime_le_iff_dvd (mirror_refund_pos hp' (hl hr)).ne'
    (Nat.mul_pos he (Nat.pow_pos hv)).ne').mp
  intro t ht
  have hu := mirror_local hp (hl hr) (prime_iff.mpr ht) hm
  have hw := mirror_layer_bound hp hl hr (prime_iff.mpr ht) hm
  rw [mirrorRefund,mirrorShare,Nat.factorization_gcd hx.ne' (Nat.mul_pos ha hb).ne',
    Finsupp.inf_apply,joint_value_mul ha hb,joint_value_mul he (Nat.pow_pos hv),
    joint_value_pow,mirror_account]
  omega

theorem MirrorSet.refund (h : MirrorSet p z (Nat.lcmUpto (tailGoal z)) d c l)
    (hp : 0<p) (hr : r∈l) (ha : MirrorRise p z r d
      (mirrorBlock p z (Nat.lcmUpto (tailGoal z)) d l r)) :
    tailWeight z r<mirrorRefund p z r l ∧
      Nat.Coprime (mirrorBlock p z (Nat.lcmUpto (tailGoal z)) d l r) (mirrorRefund p z r l) := by
  obtain ⟨_,_,_,hd,_,_,hv,hh⟩ := ha
  have hx := loss_pos (q:=p) hp (joint_index (Finset.mem_filter.mp (h.1 hr)).1).1
  have hn := lt_of_le_of_lt (Nat.le_of_dvd hx (Nat.dvd_trans hd (residual_dvd ..))) hh
  have he := lt_trans (h.due hp hr) hn
  refine ⟨?_,Nat.Coprime.of_dvd_right (Nat.gcd_dvd_left ..) hv⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=mirrorDue p z r l)
  rw [Nat.mul_comm (mirrorDue ..) (tailWeight ..),mirrorDue,mirrorRefund,residual_mul]
  exact he

end A211384Rounding
#print axioms A211384Rounding.mirror_refund_pos
#print axioms A211384Rounding.mirror_refund_route
#print axioms A211384Rounding.MirrorSet.refund
