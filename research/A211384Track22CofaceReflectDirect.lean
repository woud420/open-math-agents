import A211384Track22LevelDivisor
import A211384Track22CofaceReflectTwo

/-!
# A prime power paid at a single earlier quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem reflect_reset_misses (hu : 1<u) (he : a u=modulus u) (ht : IsPrime t) :
    ∃ s v, IsPrime s ∧ u=s*v ∧ ¬t∣Q s v := by
  apply Classical.byContradiction
  intro h
  have hd : t∣multiplier u := (multiplier_deletions hu).mpr (fun s v hs hu=>
    Classical.byContradiction fun hh=>h ⟨s,v,hs,hu,hh⟩)
  have hm : multiplier u=1 := by
    apply Nat.eq_of_mul_eq_mul_right (modulus_pos u)
    rw [multiplier_eq (by omega),Nat.one_mul,he]
  exact Nat.ne_of_gt ht.large (Nat.eq_one_of_dvd_one (hm ▸ hd))

theorem reflect_reset_power (hr : IsPrime r) (hu : 1<u)
    (he : a (r*u)=modulus (r*u)) (ht : IsPrime t) (ha : t∣Q r u)
    (hd : t^k∣multiplier u) :
    ∃ s v, IsPrime s ∧ s≠r ∧ u=s*v ∧ ¬t∣Q s (r*v) ∧ t^k∣lossDiv s r v := by
  have hl := lt_index hr.large (Nat.zero_lt_of_lt hu)
  obtain ⟨s,w,hs,hw,hm⟩ := reflect_reset_misses (by omega : 1<r*u) he ht
  have hn : s≠r := by
    rintro rfl
    have := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hs.large) hw
    exact hm (this ▸ ha)
  have hv : s∣u := (hs.coprime_of_not_dvd (d:=r)
    (fun hh=>hn ((hr.factors _ hh).resolve_left (Nat.ne_of_gt hs.large)))).dvd_of_dvd_mul_left
      ⟨w,hw⟩
  obtain ⟨v,hv⟩ := hv
  have hx : w=r*v := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hs.large)
    (by rw [←hw,hv,Nat.mul_left_comm])
  subst w
  refine ⟨s,v,hs,hn,hv,hm,?_⟩
  have hq := q_pos (Nat.zero_lt_of_lt hs.large) (Nat.pos_of_mul_pos_left
    (by omega : 0<s*v))
  have hh := (multiplier_deletions hu).mp hd s v hs hv
  exact ((ht.coprime_of_not_dvd hm).pow_left k).dvd_of_dvd_mul_right
    (Nat.dvd_trans hh ((residual_spec hq).mp (Nat.dvd_refl _)))

end A211384Rounding
#print axioms A211384Rounding.reflect_reset_misses
#print axioms A211384Rounding.reflect_reset_power
