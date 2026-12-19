import A211384Track22Missing

/-!
# How a prime power can enter a greedy modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem residual_into_pitch (hp : 1<p) (hr : 1<r) (hx : 0<x) :
    residual (Q p x) (Q r x) ∣ K p (r*x) := by
  have hz := Nat.mul_pos (by omega : 0<r) hx
  apply (residual_spec (q_pos (by omega) hx)).mpr
  apply Nat.dvd_of_mul_dvd_mul_right (positive hx)
  rw [quot,Nat.mul_assoc,quot,pitch hp hz,Nat.mul_left_comm p r]
  exact in_modulus hr (Nat.mul_pos (by omega) hx)

theorem prime_power_split (ht : IsPrime t) (hd : d∣t^(k+1)) (hw : ¬d∣t^k) :
    d=t^(k+1) := by
  obtain ⟨c,hc⟩ := hd
  by_cases ha : t∣c
  · obtain ⟨b,hb⟩ := ha
    rw [hb,Nat.mul_left_comm d t,Nat.pow_succ'] at hc
    exact False.elim (hw ⟨b,Nat.mul_left_cancel (by have := ht.large;omega : 0<t) hc⟩)
  have hh := (ht.coprime_of_not_dvd ha).symm.pow_right (k+1)
  have hv := hh.dvd_of_dvd_mul_left (by rw [Nat.mul_one,hc];exact Nat.dvd_mul_left .. :
    c∣t^(k+1)*1)
  rw [Nat.eq_one_of_dvd_one hv,Nat.mul_one] at hc
  exact hc.symm

def hasPower (u : Nat) := ∃ t k, IsPrime t ∧ u=t^(k+1)

theorem power_attained (hp : IsPrime p) (hz : 0<z) (ht : hasPower (K p z)) :
    ∃ r x, IsPrime r ∧ r≠p ∧ z=r*x ∧ K p z=residual (Q p x) (Q r x) := by
  obtain ⟨t,k,ht,hk⟩ := ht
  have ha := ht.large
  have hh : ¬K p z∣t^k := by
    intro hd
    have hl := Nat.le_of_dvd (Nat.pow_pos (by omega : 0<t)) hd
    have := lt_index ha (Nat.pow_pos (by omega : 0<t) : 0<t^k)
    rw [hk,Nat.pow_succ'] at hl
    omega
  obtain ⟨r,x,hr,hn,he,hd⟩ := factor_missing hp hz hh
  subst z
  have hv := residual_into_pitch hp.large hr.large (Nat.pos_of_mul_pos_left hz)
  rw [hk] at hv ⊢
  exact ⟨r,x,hr,hn,rfl,(prime_power_split ht hv hd).symm⟩

end A211384Rounding
#print axioms A211384Rounding.residual_into_pitch
#print axioms A211384Rounding.prime_power_split
#print axioms A211384Rounding.power_attained
