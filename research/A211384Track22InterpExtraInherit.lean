import A211384Track22InterpExtraGain

/-!
# Transferring both corrections to the common three-prime base
-/
namespace A211384Rounding

variable {r s q t x n k i : Nat}

def ThreePrimesOnly (r s t x : Nat) :=
  ∀ d, IsPrime d → d∣r*(s*(t*x)) → d=r ∨ d=s ∨ d=t

theorem interp_extra_delete {p : Nat} (hr : IsPrime r) (hs : IsPrime s)
    (ht : IsPrime t) (hx : 0<x) (hp : 0<p) (hc : ThreePrimesOnly r s t x) :
    ∀ d y, IsPrime d → r*(s*(t*x))=d*y →
      a (p*y)∣H r s (p*x)*L r s (p*(t*x)) := by
  intro d y hd he
  have h₁ := hr.large
  have h₂ := hs.large
  have h₃ := ht.large
  have hd' := hd.large
  rcases hc d hd ⟨y,he⟩ with rfl|rfl|rfl
  · rw [←Nat.mul_left_cancel (by omega : 0<d) he,Nat.mul_left_comm p s]
    exact Nat.dvd_trans (Nat.dvd_lcm_right ..) (Nat.dvd_mul_left ..)
  · rw [Nat.mul_left_comm r d] at he
    rw [←Nat.mul_left_cancel (by omega : 0<d) he,Nat.mul_left_comm p r]
    exact Nat.dvd_trans (Nat.dvd_lcm_left ..) (Nat.dvd_mul_left ..)
  rw [Nat.mul_left_comm s d,Nat.mul_left_comm r d] at he
  rw [←Nat.mul_left_cancel (by omega : 0<d) he,Nat.mul_left_comm p r,Nat.mul_left_comm p s]
  have hv := Nat.mul_pos hp hx
  have h₄ := Nat.lt_of_lt_of_le h₂ (Nat.le_mul_of_pos_right _ hv)
  have h₅ := lt_index h₁ (by omega : 0<s*(p*x))
  rw [←show H r s (p*x)*L r s (p*x)=a (r*(s*(p*x))) by
    rw [H,Nat.div_mul_cancel (Nat.dvd_trans (pair_mod h₁ h₂ hv)
      (modulus_dvd (by rw [Nat.mul_assoc];omega))),Nat.mul_assoc]]
  apply Nat.mul_dvd_mul_left
  rw [Nat.mul_left_comm p d,L,L,Nat.mul_left_comm r d,Nat.mul_left_comm s d]
  exact Nat.lcm_dvd (Nat.dvd_trans (divides (Nat.dvd_mul_left ..)) (Nat.dvd_lcm_left ..))
    (Nat.dvd_trans (divides (Nat.dvd_mul_left ..)) (Nat.dvd_lcm_right ..))

theorem interp_extra_inherit (hr : IsPrime r) (hs : IsPrime s)
    (ht : IsPrime t) (hx : 0<x) (hq : IsPrime q) (hc : ThreePrimesOnly r s t x)
    (hz : a (r*(s*(t*x)))=modulus (r*(s*(t*x))))
    (hm : a (q*(r*(s*(t*x))))=modulus (q*(r*(s*(t*x))))) :
    InterpBill q r s (t*x)∣InterpBill q r s x := by
  have h₁ := hr.large
  have h₂ := hs.large
  have h₃ := ht.large
  have h₄ := hq.large
  have hh := Nat.lt_of_lt_of_le h₃ (Nat.le_mul_of_pos_right _ hx)
  have hv := lt_index h₂ (by omega : 0<t*x)
  have hu := lt_index h₁ (by omega : 0<s*(t*x))
  have hu' := lt_index h₄ (by omega : 0<r*(s*(t*x)))
  have ha {p : Nat} (hp : 0<p)
      : a (p*(r*(s*(t*x))))∣H r s (p*x)*L r s (p*(t*x)) →
      H r s (p*(t*x))∣H r s (p*x) := by
    intro hd
    have h₅ := Nat.mul_pos hp (by omega : 0<t*x)
    apply Nat.dvd_of_mul_dvd_mul_right (pair_pos (by omega : 0<r) (by omega : 0<s) h₅)
    rw [H,Nat.div_mul_cancel (Nat.dvd_trans (pair_mod h₁ h₂ h₅)
      (modulus_dvd (by rw [Nat.mul_assoc r s,Nat.mul_left_comm s p,Nat.mul_left_comm r p]
                       have := Nat.le_mul_of_pos_left (r*(s*(t*x))) hp
                       omega))),Nat.mul_assoc r s,Nat.mul_left_comm s p,Nat.mul_left_comm r p]
    exact hd
  have h₅ {p : Nat} (hp : 0<p) (i : Nat) (hi : i<r*(s*(t*x))) (hd : i∣r*(s*(t*x))) :
      a (p*i)∣H r s (p*x)*L r s (p*(t*x)) := by
    obtain ⟨d,y,hd',he,hh⟩ := prime_deletion hi hd
    exact Nat.dvd_trans (divides (Nat.mul_dvd_mul_left _ hh))
      (interp_extra_delete hr hs ht hx hp hc d y hd' he)
  apply Nat.mul_dvd_mul
  · simpa only [Nat.one_mul] using ha (by decide : 0<1)
      (by rw [Nat.one_mul,hz];apply (part_spec ..).mpr;intro i _ hi hd;simpa only [Nat.one_mul] using h₅ (by decide : 0<1) i hi hd)
  apply ha (by omega)
  rw [hm]
  apply (part_spec ..).mpr
  intro i _ hi hd
  by_cases hv' : i∣r*(s*(t*x))
  · apply Nat.dvd_trans (divides hv')
    rw [hz]
    apply (part_spec ..).mpr
    intro j _ hj hk
    apply Nat.dvd_trans (divides (Nat.dvd_mul_left ..))
    exact h₅ (by omega : 0<q) j hj hk
  obtain ⟨d,y,hd',_,he,hh⟩ := side_delete hq hi hd hv'
  exact Nat.dvd_trans (divides hh) (interp_extra_delete hr hs ht hx (by omega) hc d y hd' he)

end A211384Rounding
#print axioms A211384Rounding.interp_extra_delete
#print axioms A211384Rounding.interp_extra_inherit
