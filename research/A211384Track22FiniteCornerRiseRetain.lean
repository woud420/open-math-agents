import A211384Track22FiniteCornerRiseConnected

/-!
# Restrict earlier denominators to a divisor of their least common multiple
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem rise_two_powers (hx : 0<x) (hy : 0<y) (ht : IsPrime t)
    (hd : t^k∣Nat.lcm x y) : t^k∣x ∨ t^k∣y := by
  by_cases hv : t∣residual x y
  · have hc := coprime_sub hv (residual_coprime_pair hx)
    rw [Nat.lcm_comm,←rise_residual_lcm hy] at hd
    exact Or.inl ((hc.pow_left k).dvd_of_dvd_mul_left hd)
  rw [←rise_residual_lcm hx] at hd
  exact Or.inr (((ht.coprime_of_not_dvd hv).pow_left k).dvd_of_dvd_mul_left hd)

variable {l : Finset Nat}

theorem rise_attain_power (g : Nat → Nat) (hg : ∀ i∈l, 0<g i)
    (ht : IsPrime t) (hk : 0<k) (hd : t^k∣l.lcm g) : ∃ i∈l, t^k∣g i := by
  induction l using Finset.induction_on with
  | empty =>
    rw [Finset.lcm_empty] at hd
    exact False.elim (Nat.ne_of_gt ht.large (Nat.eq_one_of_dvd_one
      (Nat.dvd_trans (dvd_pow_self t (by omega : k≠0)) hd)))
  | @insert i e _ ih =>
    rw [Finset.lcm_insert] at hd
    have he : ∀ j∈e, 0<g j := fun j hj=>hg j (Finset.mem_insert_of_mem hj)
    have hv : 0<e.lcm g := Nat.pos_of_dvd_of_pos
      (Finset.lcm_dvd fun j hj=>Finset.dvd_prod_of_mem g hj) (Finset.prod_pos he)
    rcases rise_two_powers (hg i (Finset.mem_insert_self ..)) hv ht hd with hh|hh
    · exact ⟨i,Finset.mem_insert_self ..,hh⟩
    obtain ⟨j,hj,hj'⟩ := ih he hh
    exact ⟨j,Finset.mem_insert_of_mem hj,hj'⟩

def riseRetained (p q s i : Nat) := Nat.gcd s (lossDiv p q i)

theorem rise_retain (hs : 0<s) (hp : 0<p) (hl : ∀ i∈l, 0< i)
    (hd : s∣debtLCM p q l) : l.lcm (riseRetained p q s)=s := by
  have hh : l.lcm (riseRetained p q s)∣s := Finset.lcm_dvd fun _ _=>Nat.gcd_dvd_left ..
  apply Nat.dvd_antisymm hh
  by_contra hn
  obtain ⟨t,k,ht,hk,hu,hv⟩ := corner_factor hs (Nat.pos_of_dvd_of_pos hh hs) hn
  obtain ⟨i,hi,hj⟩ := rise_attain_power (lossDiv p q)
    (fun i hi=>loss_pos hp (hl i hi)) ht hk (Nat.dvd_trans hu hd)
  exact hv (Nat.dvd_trans (Nat.dvd_gcd hu hj) (Finset.dvd_lcm hi))

end A211384Rounding
#print axioms A211384Rounding.rise_two_powers
#print axioms A211384Rounding.rise_attain_power
#print axioms A211384Rounding.rise_retain
