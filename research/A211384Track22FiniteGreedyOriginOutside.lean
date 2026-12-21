import A211384Track22FiniteGreedyOriginVoucherTrace

/-!
# A large obstruction survives the removal of any prescribed single row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originOutside (p z q i : Nat) := residual (originCapsLcm p z q) (a (q*i))
def originOutsideLoss (p z i : Nat) :=
  residual (originOutside p z p i ^ 2)
    (originOutside p z (p*p) i * originOutside p z 1 i)

theorem origin_outside_eq (hz : 0<z) (hq : 0<q) (hi : i∈originCaps p z) :
    originOutside p z q i * a (q*i) = originCapsLcm p z q := by
  rw [originOutside,rise_residual_lcm (origin_caps_lcm_pos hz p hq)]
  exact Nat.dvd_antisymm (Nat.lcm_dvd (Nat.dvd_refl _)
    (Finset.dvd_lcm (f:=originLeaf q) hi)) (Nat.dvd_lcm_left ..)

theorem origin_outside_pos (hz : 0<z) (hq : 0<q) (p i : Nat) :
    0<originOutside p z q i := Nat.pos_of_dvd_of_pos (residual_dvd ..)
      (origin_caps_lcm_pos hz p hq)

theorem origin_outside_loss_pos (hp : 0<p) (hz : 0<z) (i : Nat) :
    0<originOutsideLoss p z i := Nat.pos_of_dvd_of_pos (residual_dvd ..)
      (Nat.pow_pos (origin_outside_pos hz hp p i))

theorem Peak.origin_outside_bound (h : Peak p p z) (hn : ¬Nat.Prime z)
    (ha : a z=modulus z) (hb : a (p*z)=modulus (p*z)) (hi : i∈originCaps p z) :
    slots p p z < originCapsGap p z * originOutsideLoss p z i := by
  have hz := Nat.zero_lt_of_lt h.base
  have hp := h.pair.left
  have hp' := Nat.zero_lt_of_lt hp.large
  have ht := Nat.mul_pos hp' hp'
  have h₀ : 0<1 := by decide
  have hv := ((origin_caps_iff hz).mp hi).1
  have hx := rise_cut_large h.base (fun h=>hn (prime_iff.mp h)) hv
  have hw := h.before p p i h.pair hx (Nat.mul_lt_mul_of_pos_left hv.1.2.1 ht)
  have hh := Nat.mul_le_mul_right (a i*a (p*i)) hw
  rw [←Nat.mul_assoc,quot,Nat.mul_left_comm _ (a i),quot,←Nat.mul_assoc p] at hh
  have he := Nat.le_of_dvd (Nat.mul_pos (origin_outside_loss_pos hp' hz i)
    (Nat.mul_pos (origin_outside_pos hz ht p i) (origin_outside_pos hz h₀ p i)))
    ((residual_spec (Nat.pow_pos (origin_outside_pos hz hp' p i))).mp
      (Nat.dvd_refl (originOutsideLoss p z i)))
  apply Nat.lt_of_mul_lt_mul_right (a:=originCapsLcm p z (p*p)*originCapsLcm p z 1)
  apply lt_of_lt_of_le (origin_cap_compare hp h.base ha hb)
  rw [←origin_outside_eq hz ht hi,←origin_outside_eq hz h₀ hi,
    ←origin_outside_eq hz hp' hi,Nat.one_mul]
  rw [pow_two] at he
  convert Nat.mul_le_mul_left (originCapsGap p z) (Nat.mul_le_mul he hh) using 1 <;> ac_rfl

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_outside_bound
