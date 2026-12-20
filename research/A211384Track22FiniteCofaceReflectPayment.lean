import A211384Track22FiniteCofaceReflectPair
import A211384Track22CofaceReflectDirect
import A211384Track22FiniteGreedyOriginRise

/-!
# Full payment by a single earlier strict rise
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.reflect_power_rise (h : Peak p q (r*x)) (hr : IsPrime r)
    (hn : r≠q) (hx : 1<x)
    (he : a (q*(r*x))=modulus (q*(r*x))) (ht : IsPrime t) (hk : 0<k)
    (hd : t^k∣multiplier (q*x)) (ha : t^k∣Q r x) :
    ∃ s v, IsPrime s ∧ s≠r ∧ q*x=s*v ∧ 1<v ∧ (¬t∣Q s (r*v) ∨ ¬t∣Q r (s*v)) ∧
      t^k∣lossDiv s r v ∧ OriginRise p q (r*x) (t^k) := by
  have hq := h.pair.right
  have hq' := hq.large
  have hu := lt_index hq' (Nat.zero_lt_of_lt hx)
  have hd' : ∃ s v, IsPrime s ∧ s≠r ∧ q*x=s*v ∧ (¬t∣Q s (r*v) ∨ ¬t∣Q r (s*v)) ∧ t^k∣lossDiv s r v := by
    by_cases hc : t∣Q r (q*x)
    · rw [Nat.mul_left_comm] at he
      obtain ⟨s,v,hs,hsr,hv,hm,hw⟩ := reflect_reset_power hr (by omega) he ht hc hd
      exact ⟨s,v,hs,hsr,hv,.inl hm,hw⟩
    have hu' : t^k∣lossDiv r q x :=
      ((ht.coprime_of_not_dvd hc).pow_left k).dvd_of_dvd_mul_right
        (Nat.dvd_trans ha ((residual_spec (q_pos (Nat.zero_lt_of_lt hr.large)
          (Nat.zero_lt_of_lt hx))).mp (Nat.dvd_refl _)))
    refine ⟨q,x,hq,Ne.symm hn,rfl,.inr hc,?_⟩
    have hr' := Nat.zero_lt_of_lt hr.large
    have hx' := Nat.zero_lt_of_lt hx
    have hq₀ := Nat.zero_lt_of_lt hq'
    rw [loss_terms hr' hq₀ hx',Nat.mul_comm (a (r*x)),Nat.mul_comm r q,
      ←loss_terms hq₀ hr' hx'] at hu'
    exact hu'
  obtain ⟨s,v,hs,hsr,hv,h₀,h₁⟩ := hd'
  have hv' : 1<v := by
    have hc : ¬IsPrime (q*x) := fun h' => Nat.not_prime_mul (by omega) (by omega) (prime_iff.mp h')
    exact prime_complement hs (hv ▸ hc) (by omega)
  have hl : s*r*v=q*(r*x) := by rw [Nat.mul_comm s r,Nat.mul_assoc,←hv,Nat.mul_left_comm]
  refine ⟨s,v,hs,hsr,hv,hv',h₀,h₁,h.origin_earlier_payment
    ⟨hs,hr,by omega⟩ hv' ?_ ?_ (Nat.one_lt_pow hk.ne' ht.large) h₁⟩
  · rw [hl,Nat.mul_assoc p q]
    exact lt_index h.pair.left.large (Nat.mul_pos (by omega) (Nat.zero_lt_of_lt h.base))
  · rw [hl,Nat.mul_assoc p q]
    exact Nat.dvd_mul_left ..

end A211384Rounding
#print axioms A211384Rounding.Peak.reflect_power_rise
