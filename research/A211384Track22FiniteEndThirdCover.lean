import A211384Track22FiniteEndThirdFace

/-!
# Accounting for all prime deletions at a shifted index

If the two greedy multipliers equal one, every common multiple of the
shifted deletion terms contains the full shifted term.
-/
namespace A211384Rounding

variable {q z r s t x y b c : Nat}

theorem end_pair_mul (hr : 1<r) (hs : 1<s) (hx : 0<x) :
    H r s x * L r s x = a (r*(s*x)) := by
  have hv := Nat.lt_of_lt_of_le hs (Nat.le_mul_of_pos_right _ hx)
  have hu := lt_index hr (by omega : 0<s*x)
  rw [H,Nat.div_mul_cancel (Nat.dvd_trans (pair_mod hr hs hx)
    (modulus_dvd (by rw [Nat.mul_assoc];omega))),Nat.mul_assoc]

theorem end_pair_left (hq : 0<q) (hr : 1<r) (hs : 1<s) (hx : 0<x) :
    H r s (q*x)*a (q*(s*x))∣a (q*(r*(s*x))) := by
  rw [Nat.mul_left_comm q r (s*x),Nat.mul_left_comm q s,←end_pair_mul hr hs
    (Nat.mul_pos hq hx)]
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_lcm_right ..)

theorem end_pair_right (hq : 0<q) (hr : 1<r) (hs : 1<s) (hx : 0<x) :
    H r s (q*x)*a (q*(r*x))∣a (q*(r*(s*x))) := by
  rw [Nat.mul_left_comm q r (s*x),Nat.mul_left_comm q s,←end_pair_mul hr hs
    (Nat.mul_pos hq hx),Nat.mul_left_comm q r]
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_lcm_left ..)

theorem end_cover_dvd (hq : IsPrime q) (hz : 1<z)
    (hc : ∀ t x, IsPrime t → z=t*x → a (q*x)∣b) :
    a (q*z) ∣ multiplier (q*z)*multiplier z*b := by
  have hi := hq.large
  rw [←multiplier_eq (Nat.mul_pos (by omega : 0<q) (by omega : 0<z)),Nat.mul_assoc]
  apply Nat.mul_dvd_mul_left
  apply (part_spec ..).mpr
  intro i _ hl hd
  by_cases hv : i∣z
  · apply Nat.dvd_trans (divides hv)
    rw [←multiplier_eq (by omega : 0<z)]
    apply Nat.mul_dvd_mul_left
    apply (part_spec ..).mpr
    intro j _ hj hk
    obtain ⟨t,x,ht,he,hh⟩ := prime_deletion hj hk
    exact Nat.dvd_trans (divides (Nat.dvd_trans hh (Nat.dvd_mul_left ..))) (hc t x ht he)
  obtain ⟨t,x,ht,_,he,hh⟩ := side_delete hq hl hd hv
  exact Nat.dvd_trans (divides hh) (Nat.dvd_trans (hc t x ht he) (Nat.dvd_mul_left ..))

theorem end_cover_cap (hq : IsPrime q) (hz : 1<z)
    (hc : ∀ t x, IsPrime t → z=t*x → b*a (q*x)∣a (q*z)) :
    b ∣ multiplier (q*z)*multiplier z := by
  have hi := hq.large
  have ha := positive (Nat.mul_pos (by omega : 0<q) (by omega : 0<z))
  obtain ⟨t,ht,x,he⟩ := prime_factor hz
  have hd := Nat.dvd_trans (Nat.dvd_mul_right ..) (hc t x ht he)
  have hk : ∀ t x, IsPrime t → z=t*x → a (q*x)∣a (q*z)/b := by
    intro t x ht he
    rw [Nat.dvd_div_iff_mul_dvd hd]
    exact hc t x ht he
  have hh := end_cover_dvd hq hz hk
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_dvd_of_pos
    (Nat.div_dvd_of_dvd hd) ha)
  rw [Nat.mul_div_cancel' hd]
  exact hh

end A211384Rounding
#print axioms A211384Rounding.end_pair_mul
#print axioms A211384Rounding.end_pair_left
#print axioms A211384Rounding.end_pair_right
#print axioms A211384Rounding.end_cover_dvd
#print axioms A211384Rounding.end_cover_cap
