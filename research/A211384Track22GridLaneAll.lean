import A211384Track22GridLaneSmall

/-!
# Comparison with one of the three original denominators
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem lanes_odd (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hl : 3≤r) (hi : r<s) (hj : s<t) (he : ¬LaneException r s t) : Lanes r s t := by
  by_cases hv : 15≤r
  · exact .inl ⟨3,7,by unfold Lane;omega⟩
  by_cases ha : r=3
  · subst r;exact lanes_three hs ht hi hj he
  have hp := lane_small_prime hr (by omega)
  have hq := lane_small_prime hs (by omega)
  have h₁ := lane_small_prime ht (by omega)
  rcases (by omega : r=5 ∨ r=7 ∨ r=11 ∨ r=13) with rfl|rfl|rfl|rfl
  · exact lanes_five hs ht hi hj
  · by_cases hu : 14≤s
    · exact .inl ⟨3,3,by unfold Lane;omega⟩
    unfold LaneException at he
    exact .inr (.inl ⟨1,5,by unfold Lane;omega⟩)
  · by_cases hu : 14≤s
    · exact .inl ⟨3,5,by unfold Lane;omega⟩
    by_cases hw : 22≤t
    · exact .inr (.inl ⟨1,3,by unfold Lane;omega⟩)
    exact .inr (.inr (.inl ⟨3,5,by unfold Lane;omega⟩))
  exact .inl ⟨3,5,by unfold Lane;omega⟩

theorem Prior.lane_product (h : Prior n) (hr : 1<r) (hs : 1<s) (ht : 1<t)
    (hx : 0<x) (hn : r*(s*(t*x))<n) (hl : Lanes r s t) :
    Q 2 (s*(t*x))*Q 2 (r*(t*x))*Q 2 (r*(s*x))*a (r*(s*x))≤a (r*(s*(t*x))-1) ∨
    Q 2 (s*(t*x))*Q 2 (r*(t*x))*Q 2 (r*(s*x))*a (r*(t*x))≤a (r*(s*(t*x))-1) ∨
    Q 2 (s*(t*x))*Q 2 (r*(t*x))*Q 2 (r*(s*x))*a (s*(t*x))≤a (r*(s*(t*x))-1) := by
  rcases hl with ⟨k,m,hv⟩|⟨k,m,hv⟩|⟨k,m,hv⟩|⟨k,m,hv⟩|⟨k,m,hv⟩|⟨k,m,hv⟩
  · exact .inl (h.lane hr hs ht hx hn hv)
  · left
    have ha := h.lane hs hr ht hx (by rwa [Nat.mul_left_comm s r]) hv
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans ha (Nat.le_of_eq (by ac_rfl)))
  · right;left
    have ha := h.lane hr ht hs hx (by rwa [Nat.mul_left_comm t s]) hv
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans ha (Nat.le_of_eq (by ac_rfl)))
  · right;left
    have ha := h.lane ht hr hs hx (by rwa [Nat.mul_left_comm t r,Nat.mul_left_comm t s]) hv
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans ha (Nat.le_of_eq (by ac_rfl)))
  · right;right
    have ha := h.lane hs ht hr hx (by rwa [Nat.mul_left_comm t r,Nat.mul_left_comm s r]) hv
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans ha (Nat.le_of_eq (by ac_rfl)))
  right;right
  have ha := h.lane ht hs hr hx (by rwa [Nat.mul_left_comm s r,Nat.mul_left_comm t r,
    Nat.mul_left_comm t s]) hv
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans ha (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.lanes_odd
#print axioms A211384Rounding.Prior.lane_product
