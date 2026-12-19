import A211384Track22FiniteEndThirdPrice
import A211384Track22WideChoice

/-!
# Strict increase and a missing divisor at the widest base
-/
namespace A211384Rounding

variable {p q r s t x z : Nat}

theorem Widest.end_gain (hw : Widest p q (r*(s*x))) (h : Peak p q (r*(s*x)))
    (hr : IsPrime r) (hs : IsPrime s) (ho : p≠2 ∨ s≠2) (hl : s<q) (hx : 0<x)
    (hj : JumpThree p q (r*(s*x))) :
    G p s (r*x)<H p s (r*x) ∧ H r s (p*x)∣lowerCharges p r s x ∧
      G p s (r*x)*Q p (r*(s*x))=H p s (r*x)*Q p (r*x) := by
  have hp := h.pair.left
  have hh := Nat.lt_of_lt_of_le hr.large (Nat.le_mul_of_pos_right _ hx)
  have hi := Nat.lt_of_lt_of_le hs.large (Nat.le_mul_of_pos_right _ hx)
  have hv := lt_index hr.large (by omega : 0<s*x)
  have hu := lt_index hp.large (by omega : 0<r*(s*x))
  have hd := end_pair_shifted_reset hp hr hs hx (reset_large (by omega) hj.1)
    (reset_large (by omega) hj.2.1)
  rw [Nat.mul_left_comm r s] at hw h ⊢
  have he := Nat.lt_of_le_of_lt (h.chain hs ho hh).1 (hw.strict h hs (by omega) ho hl)
  have ha : deleted p s (r*x)*G p s (r*x)=Q p (r*x) := residual_mul ..
  rw [←delete_quot hp.large hs.large hh,←ha] at he ⊢
  exact ⟨Nat.lt_of_mul_lt_mul_left he,hd,by ac_rfl⟩

theorem Widest.end_repeat (hw : Widest r q (r*(s*t))) (h : Peak r q (r*(s*t)))
    (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t) (hi : r<s) (hl : s<q)
    (hj : JumpThree r q (r*(s*t))) :
    G r s (r*t)<H r s (r*t) ∧ H r s (r*t)∣multiplier (r*(s*r)) ∧
      G r s (r*t)*Q r (r*(s*t))=H r s (r*t)*Q r (r*t) ∧
      ¬a (r*(s*r))∣L r s (r*t) := by
  have hr' := hr.large
  have ht' := ht.large
  have hv := Nat.lt_of_lt_of_le hs.large (Nat.le_mul_of_pos_right _ (by omega : 0<t))
  have hu := lt_index hr' (by omega : 0<s*t)
  have hf := lt_index hr' (by omega : 0<r*(s*t))
  have hc : ¬ThreeDistinct (r*(s*r)) := by
    rintro ⟨i,j,k,hi',hj',hk',hij,hik,hjk,h₁,h₂,h₃⟩
    have := fix_three_dvd hr hs hr hi' h₁
    have := fix_three_dvd hr hs hr hj' h₂
    have := fix_three_dvd hr hs hr hk' h₃
    omega
  have hm := reset_large (by omega) hj.2.1
  rw [show r*(r*(s*t))=t*(r*(s*r)) by ac_rfl] at hm
  obtain ⟨ha,_,he⟩ := hw.end_gain h hr hs (by omega) hl (by omega) hj
  have hd := end_third_charge ht hr hs hi (by omega) hc hm
  rw [Nat.mul_comm t r] at hd
  refine ⟨ha,hd,he,?_⟩
  intro hn
  rw [end_third_modulus ht hr hs hi (by omega) hc,Nat.mul_comm t r,
    Nat.lcm_eq_left hn] at hm
  have hh := end_pair_mul hr' hs.large (Nat.mul_pos (by omega : 0<r) (by omega : 0<t))
  rw [show r*(s*(r*t))=t*(r*(s*r)) by ac_rfl,hm] at hh
  have hg : 0<G r s (r*t) := Nat.gcd_pos_of_pos_left _
    (q_pos (by omega) (Nat.mul_pos (by omega) (by omega)))
  have hp := pair_pos (by omega : 0<r) (by omega : 0<s)
    (Nat.mul_pos (by omega : 0<r) (by omega : 0<t))
  have := Nat.eq_of_mul_eq_mul_right hp (hh.trans (Nat.one_mul _).symm)
  omega

end A211384Rounding
#print axioms A211384Rounding.Widest.end_gain
#print axioms A211384Rounding.Widest.end_repeat
