import A211384Track22PrimeTouch

/-!
# The two greedy sources cover the base at a first occurrence
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem source_overlap (ha : SideSource p z t x u) (hb : SideSource q z t y v)
    (hd : Nat.Coprime u v) : ∃ d, 0<d ∧ x=v*d ∧ y=u*d ∧ z=(u*v)*d ∧ Nat.lcm x y=z := by
  have hu := ha.larger
  have hv := hb.larger
  have hx := ha.positive
  obtain ⟨d,he⟩ := hd.mul_dvd_of_dvd_of_dvd ⟨x,ha.base⟩ ⟨y,hb.base⟩
  have h₁ : x=v*d := Nat.mul_left_cancel (by omega : 0<u)
    (ha.base.symm.trans (he.trans (Nat.mul_assoc ..)))
  have h₂ : y=u*d := Nat.mul_left_cancel (by omega : 0<v)
    (hb.base.symm.trans (he.trans (by ac_rfl)))
  rw [h₁] at hx
  refine ⟨d,Nat.pos_of_mul_pos_left hx,h₁,h₂,he,?_⟩
  rw [h₁,h₂,Nat.lcm_mul_right,Nat.lcm_comm,
    Nat.lcm_eq_mul_iff.mpr (Or.inr (Or.inr hd.gcd_eq_one)),he]

theorem SideSource.transfer_all (hs : SideSource p z t x u)
    (hf : FirstSupport p q z t) (hp : 0<p) (hq : 0<q) (ht : IsPrime t)
    (hd : t^k∣lossDiv p q z) (hx : 1<x) :
    ∀ r w, 1<r → r∣u → z=r*w → t^k∣lossDiv p r (q*w) := by
  intro r w hr h₁ hw
  have hh := hs.clean_prime hp h₁ (by omega) hw
  obtain ⟨v,he⟩ := h₁
  have hm := hs.base
  rw [hw,he,Nat.mul_assoc] at hm
  have hv := Nat.pos_of_mul_pos_left (show 0<r*v by rw [←he];have := hs.larger;omega)
  have hl := Nat.le_mul_of_pos_left x hv
  rw [←Nat.mul_left_cancel (by omega : 0<r) hm] at hl
  have h₂ := hf w (by omega) ⟨r,by rw [Nat.mul_comm,←hw]⟩
    (by rw [hw];exact lt_index hr (by omega))
  subst z
  exact move_loss hp hq (by omega) (by omega) hh hd (ht.coprime_of_not_dvd h₂)

end A211384Rounding
#print axioms A211384Rounding.source_overlap
#print axioms A211384Rounding.SideSource.transfer_all
