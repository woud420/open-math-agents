import A211384Track22InterpExtraBound

/-!
# The single correction need only be paid at the earlier base
-/
namespace A211384Rounding

variable {q r s t x z k : Nat}

theorem interp_extra_single_dvd (hr : IsPrime r) (hs : IsPrime s)
    (ht : IsPrime t) (hx : 0<x) (hc : ThreePrimesOnly r s t x)
    (hz : a (r*(s*(t*x)))=modulus (r*(s*(t*x)))) :
    H r s (t*x)∣H r s x := by
  have h₁ := hr.large
  have h₂ := hs.large
  have hh := Nat.lt_of_lt_of_le ht.large (Nat.le_mul_of_pos_right _ hx)
  have hv := lt_index h₂ (by omega : 0<t*x)
  have hu := lt_index h₁ (by omega : 0<s*(t*x))
  have h₃ : 0<t*x := by omega
  apply Nat.dvd_of_mul_dvd_mul_right (pair_pos (by omega : 0<r) (by omega : 0<s) h₃)
  rw [H,Nat.div_mul_cancel (Nat.dvd_trans (pair_mod h₁ h₂ h₃)
    (modulus_dvd (by rw [Nat.mul_assoc];omega))),Nat.mul_assoc r s,hz]
  apply (part_spec ..).mpr
  intro i _ hi hd
  obtain ⟨d,y,hd',he,hh⟩ := prime_deletion hi hd
  apply Nat.dvd_trans (divides hh)
  simpa only [Nat.one_mul] using interp_extra_delete hr hs ht hx (by decide : 0<1) hc d y hd' he

theorem Peak.interp_extra_triple_one_sided (h : Peak 2 q (r*(s*(t*x))))
    (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t) (hx : 0<x)
    (hg : 100≤r) (hl : r<s) (hc : ThreePrimesOnly r s t x)
    (ha : (test 2 q (r*(s*(t*x)))).oneSided (a (r*(s*(t*x))-1)+2))
    (hf : (test 2 q (r*(s*(t*x)))).fits (a (r*(s*(t*x))-1)+2))
    (hb : k^3*H r s x ^ 6 ≤ Q 2 (r*(s*(t*x)))) :
    k*a (r*(s*(t*x))) ≤ Q 2 (q*(r*(s*(t*x))))*a (r*(s*(t*x))-1) := by
  have hh := Nat.lt_of_lt_of_le ht.large (Nat.le_mul_of_pos_right _ hx)
  have hu := Nat.le_mul_of_pos_right r (Nat.mul_pos (by omega : 0<s) (by omega : 0<t*x))
  have hz := (h.step_resets (by omega) (by omega) ha hf).1
  have hv := Nat.le_of_dvd (interp_extra_h_pos hr.large hs.large hx)
    (interp_extra_single_dvd hr hs ht hx hc hz)
  exact h.interp_extra_one_sided hh hg hl ha hf (odd_prime_not_even hr (by omega))
    (odd_prime_not_even hs (by omega)) (Nat.le_trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv _)) hb)

end A211384Rounding
#print axioms A211384Rounding.interp_extra_single_dvd
#print axioms A211384Rounding.Peak.interp_extra_triple_one_sided
