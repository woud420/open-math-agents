import A211384Track22InterpNearFit

/-!
# The pointwise endpoint bound for nearby odd factors
-/
namespace A211384Rounding

variable {q r s x : Nat}

theorem Prior.interp_near (h : Prior (2*q*(r*(s*x)))) (hx : 5≤x)
    (hq : 3≤q) (hr : 5≤r) (hs : r+2≤s) (hi : s<2*r) (ho : ¬2∣r) (ho' : ¬2∣s)
    (ha : Q r (s*x)=Q r x) (hb : Q s (r*x)=Q s x)
    (hc : Q r (s*(q*x))=Q r (q*x)) :
    a (r*(s*x)) ≤ Q 2 (q*(r*(s*x)))*a (r*(s*x)-1) := by
  obtain ⟨j,w,k,hj,hj',hw,hk,hw',hk',hd,hu⟩ := interp_near_fit hx hq hr hs hi
  have hn := lt_index (by omega : 1<2*q) (Nat.mul_pos (by omega : 0<r)
    (Nat.mul_pos (by omega : 0<s) (by omega : 0<x)))
  have hh := h.interp_jump_pair (by omega) (by omega) (by omega) ho ho' hn ha hb hw hw' hk'
  have hy := Nat.le_mul_of_pos_right q (by omega : 0<x)
  rw [Nat.mul_assoc 2 q,Nat.mul_left_comm q r,Nat.mul_left_comm q s] at h
  rw [Nat.mul_left_comm q r,Nat.mul_left_comm q s]
  apply h.interp_jump_pay ho ho' hi (by omega) hc
  apply h.interp_jump_move hw hj hk (.inr hj') hd hu _ hh
  have h₁ := Nat.le_mul_of_pos_left ((2*s-1)*(q*x)) (by omega : 0<r)
  rw [Nat.mul_left_comm 2 r,←Nat.mul_assoc 2 s]
  exact Nat.lt_of_le_of_lt h₁ (Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_right (by omega) (by omega)) (by omega))

theorem Peak.interp_near (h : Peak 2 q (r*(s*x))) (hr : IsPrime r)
    (hs : IsPrime s) (hg : 5≤r) (hl : r<s) (hi : s<2*r) (hx : r≤x)
    (ht : ¬ThreeDistinct (r*(s*x))) (ha : a (r*(s*x))=modulus (r*(s*x)))
    (hc : a (q*(r*(s*x)))=modulus (q*(r*(s*x)))) :
    a (r*(s*x))≤Q 2 (q*(r*(s*x)))*a (r*(s*x)-1) := by
  have hq := h.pair.right.large
  have ho := h.pair.odd
  have hr' := odd_prime_not_even hr (by omega)
  have hs' := odd_prime_not_even hs (by omega)
  have hn := lt_index hq (Nat.mul_pos (by omega : 0<r) (Nat.mul_pos
    (by omega : 0<s) (by omega : 0<x)))
  have hn' := lt_index (by decide : 1<2) (Nat.zero_lt_of_lt hn)
  rw [←Nat.mul_assoc 2 q] at hn'
  have hf : Face r s x := by
    have hh := pair_mod hr.large hs.large (by omega : 0<x)
    rw [Nat.mul_assoc] at hh
    rw [Face,ha]
    exact Nat.dvd_antisymm (offset_cover_pair hr hs (all_or_extra hr hs (by omega) ht)) hh
  have h₁ := (hf.tie h.before hr hs (by omega) (by omega) (by omega)).2.2
  have h₂ := (hf.lift_eq h.before h.pair.right hr hs (by omega) ht (by omega) hn' hc).2.2.1
  exact h.before.interp_near (by omega) (by omega) hg (by omega) hi hr' hs' h₁.1 h₁.2 h₂

end A211384Rounding
#print axioms A211384Rounding.Prior.interp_near
#print axioms A211384Rounding.Peak.interp_near
