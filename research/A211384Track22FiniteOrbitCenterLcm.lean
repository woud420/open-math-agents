import A211384Track22FiniteOrbitCenterIntersection

/-!
# Applying the quotient bound directly at a composite deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_center_lcm_term (h : Peak p q z)
    (hd : m∣z) (ho : ¬2∣m) (hk : 0<k) (hq : m^k<q) :
    Q p z^k<cofaceFree p z (z/m)^k*Q q z := by
  have hv : ∀ r∈({m} : Finset Nat), ¬2∣r ∧ r∣z := by
    intro r hr
    obtain rfl := Finset.mem_singleton.mp hr
    exact ⟨ho,hd⟩
  have hu := h.orbit_center_total hv hk (by simpa)
  have hz := Nat.zero_lt_of_lt h.base
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hx := Nat.div_pos (Nat.le_of_dvd hz hd) (Nat.pos_of_dvd_of_pos hd hz)
  exact lt_of_lt_of_le hu (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (Nat.le_of_dvd (coface_free_pos hp hx) (orbit_common_dvd hp hz
      (Finset.mem_singleton_self m) hd)) _))

variable {l : Finset Nat}

theorem orbit_center_lcm_index (hz : 0<z) (hd : ∀ r∈l, ¬2∣r ∧ r∣z)
    (hm : m=l.lcm id) :
    m∣z ∧ ¬2∣m ∧ m≤∏ r∈l,r := by
  subst m
  have hu : l.lcm id∣∏ r∈l,r := Finset.lcm_dvd fun i hi=>Finset.dvd_prod_of_mem _ hi
  have hv : 0<∏ r∈l,r := Finset.prod_pos fun i hi=>Nat.pos_of_dvd_of_pos (hd i hi).2 hz
  refine ⟨Finset.lcm_dvd fun i hi=>(hd i hi).2,?_,Nat.le_of_dvd hv hu⟩
  intro he
  obtain ⟨r,hr,hv⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun r : Nat=>r)).mp
    (Nat.dvd_trans he hu)
  exact (hd r hr).1 hv

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_center_lcm_term
#print axioms A211384Rounding.orbit_center_lcm_index
