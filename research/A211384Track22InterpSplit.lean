import A211384Track22InterpSplitFit
import A211384Track22FaceCase

/-!
# Bounding the jump by the endpoint when q is at most the larger odd prime
-/
namespace A211384Rounding

variable {q r s k m x : Nat}

theorem interp_split_cancel (hx : 0<x) (hq : 0<q) (hr : 0<r) (hs : 0<s)
    (ha : Q r (s*x)=Q r x) (hb : Q r (s*(q*x))=Q r (q*x))
    (ht : Q r x*Q r (q*x)*(a (s*x)*a (s*(q*x)))≤
      a (r*(s*x)-1)*a (2*q*(r*(s*x)))) :
    a (r*(s*x))≤Q 2 (q*(r*(s*x)))*a (r*(s*x)-1) := by
  rw [←ha,←hb,Nat.mul_mul_mul_comm,quot,quot,Nat.mul_left_comm s q,
    Nat.mul_left_comm r q] at ht
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos hq
    (Nat.mul_pos hr (Nat.mul_pos hs hx))))
  rw [Nat.mul_right_comm,quot,←Nat.mul_assoc 2 q,Nat.mul_comm (a (2*q*_))]
  exact ht

theorem Prior.interp_split (h : Prior (2*q*(r*(s*x)))) (hx : 1<x)
    (hq : 3≤q) (hr : 19≤r) (hs : r<s) (ho : ¬2∣s) (hl : q≤s)
    (ha : Q r (s*x)=Q r x) (hb : Q r (s*(q*x))=Q r (q*x)) :
    a (r*(s*x))≤Q 2 (q*(r*(s*x)))*a (r*(s*x)-1) := by
  obtain ⟨k,m,hk,hm,hm',h₁,h₂,h₃,h₄⟩ := interp_split_fit hq hr hs hl
  have hn := lt_index (by omega : 1<2*q) (Nat.mul_pos (by omega : 0<r)
    (Nat.mul_pos (by omega : 0<s) (by omega : 0<x)))
  have h₅ := h.interp_split_low hx (by omega) (by omega) ho hk hn h₃
  have h₆ := h.interp_split_high hx (by omega) (by omega) hk hm hm' h₄
  have h₇ := interp_split_factor (by omega : 0<x) hk h₁
  have h₈ := interp_split_factor (Nat.mul_pos (by omega : 0<q) (by omega : 0<x))
    (by decide : 0<3) (by rwa [Nat.mul_comm m 3] : r≤m*3)
  apply interp_split_cancel (by omega) (by omega) (by omega) (by omega) ha hb
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul h₇ h₈))
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul h₅ h₆))

theorem Peak.interp_split (h : Peak 2 q (r*(s*x))) (hr : IsPrime r)
    (hs : IsPrime s) (hg : 19≤r) (hl : r<s) (hx : 1<x) (hv : q≤s)
    (ht : ¬ThreeDistinct (r*(s*x))) (ha : a (r*(s*x))=modulus (r*(s*x)))
    (hc : a (q*(r*(s*x)))=modulus (q*(r*(s*x)))) :
    a (r*(s*x))≤Q 2 (q*(r*(s*x)))*a (r*(s*x)-1) := by
  have hq := h.pair.right.large
  have ho := h.pair.odd
  have hn := lt_index hq (Nat.mul_pos (by omega : 0<r) (Nat.mul_pos
    (by omega : 0<s) (by omega : 0<x)))
  have hn' := lt_index (by decide : 1<2) (Nat.zero_lt_of_lt hn)
  rw [←Nat.mul_assoc 2 q] at hn'
  have hf : Face r s x := by
    have hh := pair_mod hr.large hs.large (by omega : 0<x)
    rw [Nat.mul_assoc] at hh
    rw [Face,ha]
    exact Nat.dvd_antisymm (offset_cover_pair hr hs (all_or_extra hr hs (by omega) ht)) hh
  have h₁ := (hf.tie h.before hr hs (by omega) hx (by omega)).2.2.1
  have h₂ := (hf.lift_eq h.before h.pair.right hr hs hx ht (by omega) hn' hc).2.2.1
  exact h.before.interp_split hx (by omega) hg hl (odd_prime_not_even hs (by omega)) hv h₁ h₂

end A211384Rounding
#print axioms A211384Rounding.interp_split_cancel
#print axioms A211384Rounding.Prior.interp_split
#print axioms A211384Rounding.Peak.interp_split
