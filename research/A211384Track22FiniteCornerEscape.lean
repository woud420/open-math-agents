import A211384Track22OriginCornerPower
import A211384Track22FiniteCornerCap
import A211384Track22FiniteTieFundSlots
import A211384Track22FiniteRungGapDescent

/-!
# An earlier denominator or two multipliers sharing a new prime power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem corner_slot_limit (hp : 1<p) (hq : 1<q) (hz : 0<z) :
    slots p q z+1≤requirement p q z := by
  have hv := tie_share_slots hp hq hz
  rwa [tie_share_formula hp hq hz,Nat.mul_comm (modulus _)] at hv

theorem Peak.corner_large (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hu : 0<u) (hb : 0<b)
    (ht : 2*(b^z.log2*u)≤a (z-1)) : ¬CornerBound p q z u ∨ ¬CornerFull p q z b := by
  by_cases hc : CornerBound p q z u
  · right
    intro hd
    obtain ⟨_,h₁,h₂⟩ := h.step_resets (by omega) (by omega) hs hf
    have hg := Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos hb) hu)
      (corner_cap h.pair.left h.pair.right (by omega) h₁ h₂ hc hd)
    have := Nat.le_trans (corner_slot_limit h.pair.left.large h.pair.right.large (by omega)) hg
    omega
  exact .inl hc

def CornerEscape (p q z b : Nat) :=
  ∃ i j t k, CornerIndex z i ∧ CornerIndex z j ∧ Nat.lcm i j=z ∧
    IsPrime t ∧ 0<k ∧ t^k∣cornerNew p q z i j ∧ t^k∣multiplier (p*i) ∧
    t^k∣multiplier (q*j) ∧ t^k∣requirement p q z ∧ ¬t^k∣b

theorem corner_escape (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hb : 0<b) (hl : ¬CornerFull p q z b) : CornerEscape p q z b := by
  unfold CornerFull at hl
  push Not at hl
  obtain ⟨i,j,hi,hj,he,hn⟩ := hl
  have hu := corner_new_raw (z:=z) hp hq hi.1 hj.1
  have hv := Nat.dvd_trans hu (corner_raw_need hp hq hz hi hj)
  obtain ⟨t,k,ht,hk,hd,hv'⟩ :=
    corner_factor (Nat.pos_of_dvd_of_pos hv (requirement_pos hp hq hz)) hb hn
  have hg := Nat.dvd_trans hd (corner_charge hp hq hi.1 hj.1)
  exact ⟨i,j,t,k,hi,hj,he,ht,hk,hd,Nat.dvd_trans hg (Nat.gcd_dvd_left ..),
    Nat.dvd_trans hg (Nat.gcd_dvd_right ..),Nat.dvd_trans hd hv,hv'⟩

end A211384Rounding
#print axioms A211384Rounding.corner_slot_limit
#print axioms A211384Rounding.Peak.corner_large
#print axioms A211384Rounding.corner_escape
