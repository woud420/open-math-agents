import A211384Track22InterpFarChoose

/-!
# Converting an earlier squared quotient cost into the pointwise endpoint bound
-/
namespace A211384Rounding

variable {r s q i j x n z k t : Nat}

theorem Prior.interp_far_pay (h : Prior (2*(r*(s*(q*x))))) (hx : 1<x)
    (ho : ¬2∣r) (hs : 2*r-1≤s) (hq : 3≤q) (hg : r≤x)
    (he : Q r (s*(q*x))=Q r (q*x))
    (hi : 0<i) (hu : r*i<2*s) (hj : 0<j) (hk : 0<k) (ho' : ¬2∣k ∨ ¬2∣j)
    (ht' : 0<t) (hl : s*q≤(2*r-1)*(j*t)) (hv : k*(j*t)≤i*q)
    (hh : a z^2≤a (z-1)^2*Q k (t*x)) :
    a z≤Q 2 (r*(s*(q*x)))*a (z-1) := by
  have hq' : 0<q := by omega
  have hs' : 0<s := by omega
  have hx' := Nat.le_mul_of_pos_left x hq'
  have hy := Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_right hu (by omega : 0<q*x)) (by omega : 0<r)
  rw [Nat.mul_assoc r i,Nat.mul_assoc 2,Nat.mul_left_comm r 2] at hy
  have hd := Nat.le_mul_of_pos_left (i*(q*x)) (by omega : 0<r)
  have hd' := Nat.le_mul_of_pos_left (r*(i*(q*x))) (by omega : 0<r)
  have ht := Nat.mul_le_mul_right x hv
  rw [Nat.mul_assoc,Nat.mul_assoc j,Nat.mul_assoc i] at ht
  have h₁ := h.end_repeat ho (by omega) hi (Nat.le_refl _) hy
  have h₂ := Nat.mul_lt_mul_of_pos_right (by omega : 2*r-1<2*r)
    (Nat.mul_pos hs' (by omega : 0<q*x))
  rw [Nat.mul_assoc 2] at h₂
  have h₃ := Nat.mul_le_mul_right x hl
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc j] at h₃
  obtain ⟨d,hd₁,hd₂,hd₃⟩ := ceil_mul (show 0<2*r-1 by omega)
    (Nat.mul_pos hs' (by omega : 0<q*x))
  rw [Nat.mul_comm d] at hd₂ hd₃
  have hd₄ : d≤j*(t*x) := by
    apply Nat.le_of_not_lt
    intro hh
    have := Nat.mul_le_mul_left (2*r-1) (show j*(t*x)+1≤d by omega)
    rw [Nat.mul_add,Nat.mul_one] at this
    omega
  have hw := Nat.le_mul_of_pos_left x ht'
  have h₄ := h.interp_jump_move (by omega : 1<t*x) hj hk ho' hd₄ ht (by omega) hh
  have h₅ := Nat.mul_le_mul_right x hq
  have h₆ := Nat.mul_le_mul hs (show 2*r-1≤q*x by omega)
  have h₇ : 1<d := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2*r-1)
    rw [Nat.mul_one]
    have := Nat.mul_lt_mul_of_pos_left (show 1<q*x by omega) hs'
    rw [Nat.mul_one] at this
    omega
  have h₈ : (2*r-1)*((2*r-1)*d)<2*(r*(s*(q*x))) := by
    have ht' := Nat.mul_lt_mul_of_pos_left hd₃ (by omega : 0<2*r-1)
    rw [Nat.mul_add] at ht'
    have hv' : (2*r-1)*(s*(q*x))=2*(r*(s*(q*x)))-s*(q*x) := by
      rw [Nat.sub_mul,Nat.one_mul,Nat.mul_assoc]
    have := Nat.le_mul_of_pos_left (s*(q*x)) (by omega : 0<r)
    omega
  have h₉ := h.end_square (by omega : ¬2∣2*r-1) h₇ hd₂ h₈
  have hc : EndCost r s (q*x) (Q 2 (r*(s*(q*x)))) := by
    unfold EndCost
    rw [←quot 2 (r*(s*(q*x))),Nat.mul_assoc,face_product he]
    exact Nat.le_refl _
  have h₀ := hc.compare (by omega) (by omega) hs' h₁ h₉
  have hh' := Nat.le_trans h₄ (Nat.mul_le_mul_left _ h₀)
  rw [←Nat.mul_assoc,←Nat.mul_pow,Nat.mul_comm (a (z-1))] at hh'
  apply Nat.le_of_not_lt
  intro hl'
  exact Nat.not_le_of_lt (Nat.pow_lt_pow_left hl' (by decide : 2≠0))
    (Nat.le_of_mul_le_mul_right hh' (positive hd₁))

end A211384Rounding
#print axioms A211384Rounding.Prior.interp_far_pay
