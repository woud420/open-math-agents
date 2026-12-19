import A211384Track22FiniteEndThirdSplit

/-!
# The residual contribution of a deleted multiplier at a reset
-/
namespace A211384Rounding

variable {q z r s x b c : Nat}

theorem end_third_modulus (hq : IsPrime q) (hr : IsPrime r) (hs : IsPrime s)
    (hl : r<s) (hx : 0<x) (hc : ¬ThreeDistinct (r*(s*x))) :
    modulus (q*(r*(s*x)))=Nat.lcm (L r s (q*x)) (a (r*(s*x))) := by
  have h₁ := hr.large
  have h₂ := hs.large
  have h₃ := hq.large
  refine Nat.dvd_antisymm ?_ (Nat.lcm_dvd ?_
    (in_modulus h₃ (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hx))))
  · apply (part_spec ..).mpr
    intro i _ hi hd
    by_cases hv : i∣r*(s*x)
    · exact Nat.dvd_trans (divides hv) (Nat.dvd_lcm_right ..)
    obtain ⟨t,d,ht,_,he,hv'⟩ := side_delete hq hi hd hv
    have hh : t=r ∨ t=s := by
      by_cases hh : t=r
      · exact .inl hh
      right
      exact Classical.byContradiction (fun hn => hc ⟨r,s,t,hr,hs,ht,by omega,Ne.symm hh,
        Ne.symm hn,Nat.dvd_mul_right ..,Nat.dvd_trans (Nat.dvd_mul_right ..)
        (Nat.dvd_mul_left ..),⟨d,he⟩⟩)
    refine Nat.dvd_trans (divides hv') (Nat.dvd_trans ?_ (Nat.dvd_lcm_left ..))
    rcases hh with rfl|rfl
    · rw [←Nat.mul_left_cancel (by omega : 0<t) he,Nat.mul_left_comm q s]
      exact Nat.dvd_lcm_right ..
    rw [Nat.mul_left_comm r t] at he
    rw [←Nat.mul_left_cancel (by omega : 0<t) he,Nat.mul_left_comm q r]
    exact Nat.dvd_lcm_left ..
  rw [Nat.mul_left_comm q r,Nat.mul_left_comm q s,←Nat.mul_assoc]
  exact pair_mod h₁ h₂ (Nat.mul_pos (by omega) hx)

theorem end_third_charge (hq : IsPrime q) (hr : IsPrime r) (hs : IsPrime s)
    (hl : r<s) (hx : 0<x) (hc : ¬ThreeDistinct (r*(s*x)))
    (hm : a (q*(r*(s*x)))=modulus (q*(r*(s*x)))) :
    H r s (q*x)∣multiplier (r*(s*x)) := by
  have h₁ := hr.large
  have h₂ := hs.large
  have h₃ := hq.large
  have hz := Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s) hx)
  have hi := Nat.lt_of_lt_of_le h₂ (Nat.le_mul_of_pos_right _ hx)
  have ht := lt_index h₁ (by omega : 0<s*x)
  have hu := lt_index h₃ hz
  have hh : H r s (q*x)=residual (a (r*(s*x))) (L r s (q*x)) := by
    apply end_third_cancel (pair_pos (by omega) (by omega) (Nat.mul_pos (by omega) hx))
    rw [Nat.mul_comm,H,Nat.div_mul_cancel (Nat.dvd_trans (pair_mod h₁ h₂
      (Nat.mul_pos (by omega) hx)) (modulus_dvd (by rw [Nat.mul_assoc r s,
        Nat.mul_left_comm s q,Nat.mul_left_comm r q];omega))),
      Nat.mul_assoc r s,Nat.mul_left_comm s q,Nat.mul_left_comm r q,hm,
      end_third_modulus hq hr hs hl hx hc]
  rw [hh,residual_spec (positive hz),←multiplier_eq hz]
  apply Nat.mul_dvd_mul_left
  apply Nat.dvd_trans (offset_cover_pair hr hs (all_or_extra hr hs (by omega) hc))
  unfold L
  apply Nat.lcm_dvd
  · rw [Nat.mul_left_comm r q]
    exact Nat.dvd_trans (divides (Nat.dvd_mul_left ..)) (Nat.dvd_lcm_left ..)
  rw [Nat.mul_left_comm s q]
  exact Nat.dvd_trans (divides (Nat.dvd_mul_left ..)) (Nat.dvd_lcm_right ..)

theorem end_third_price (hq : IsPrime q) (hr : IsPrime r) (hs : IsPrime s)
    (hl : r<s) (hx : 0<x) (hc : ¬ThreeDistinct (r*(s*x)))
    (hm : a (q*(r*(s*x)))=modulus (q*(r*(s*x))))
    (hg : c*Q r (q*x)<Q r (s*(q*x))) :
    c*G r s (q*x)<multiplier (r*(s*x)) := by
  have h₁ := hr.large
  have h₂ := hs.large
  have hz := Nat.mul_pos (by omega : 0<r) (Nat.mul_pos (by omega : 0<s) hx)
  exact Nat.lt_of_lt_of_le (end_third_gain h₁ h₂ (Nat.lt_of_lt_of_le hq.large
    (Nat.le_mul_of_pos_right _ hx)) hg)
    (Nat.le_of_dvd (mul_pos_of_step hz) (end_third_charge hq hr hs hl hx hc hm))

end A211384Rounding
#print axioms A211384Rounding.end_third_modulus
#print axioms A211384Rounding.end_third_charge
#print axioms A211384Rounding.end_third_price
