import A211384Track22FiniteTieFarGroup

/-!
# Every triple with large second prime pays the additional doubling factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_fifteen_wide (h : Prior n)
    (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r) (hy : 0<y)
    (hi : p<q) (hj : q<r) (hc : ThreePrimesOnly p q r y)
    (hd : p*(q*(r*y))≤2*u) (he : p*(q*(r*y))≤3*v) (hn : v<n)
    (hm : 400≤q) (hu : u<n) :
    modulus (p*(q*(r*y)))*a (r*y)≤a u*a v := by
  by_cases hl : 36≤p
  · have hv := Nat.mul_le_mul_right (q*(r*y)) hl
    exact h.tie_fifteen_grouped hp hq hr hy hi hj hc (by omega) he hn hl hm hu
  have hp' := hp.large
  obtain ⟨k,hk,ho,ha,hb⟩ := interp_odd_near (by omega : 0<q)
    (Nat.mul_pos (by omega : 0<p) (by omega : 0<r))
  have h₁ := Nat.mul_le_mul_right r (by omega : p≤35)
  have h₂ := Nat.mul_le_mul_right r hm
  have h₃ : 3*k≤r := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<q)
    rw [Nat.mul_assoc,Nat.mul_comm r q]
    omega
  have h₄ := Nat.mul_le_mul_left p (Nat.mul_le_mul_right (q*y) h₃)
  rw [Nat.mul_assoc,Nat.mul_left_comm p 3,Nat.mul_left_comm r q] at h₄
  have h₅ := Nat.mul_le_mul_right (q*(r*y)) hp'
  exact h.small_mod_fit hp hq hr hy hc hk (.inr ho) ha (by omega) (by omega) hn

theorem Prior.tie_fifteen_large (h : Prior n) (ht : 600≤t) (hx : 0<x)
    (hn : 5*(t*x)<n) (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hi : p<q) (hj : q<r) (hy : 0<y) (hc : ThreePrimesOnly p q r y)
    (hd : p*(q*(r*y))≤6*(t*x)) (hv : 400≤q) :
    Q 2 (15*x)*(p*(q*(r*y)))*modulus (p*(q*(r*y)))≤a (3*(t*x))*a (5*(t*x)) := by
  have hw := Nat.mul_le_mul_right (r*y) (Nat.mul_le_mul hp.large hq.large)
  rw [Nat.mul_assoc p q] at hw
  have hh := h.tie_fifteen_wide hp hq hr hy hi hj hc
    (by omega : p*(q*(r*y))≤2*(3*(t*x))) (by omega : p*(q*(r*y))≤3*(2*(t*x)))
    (by omega) hv (by omega)
  have ha := Nat.le_mul_of_pos_right r hy
  have hb := h.small_cube (by omega : 324≤r*y) (by omega)
  have hc' := Nat.mul_le_mul (by omega : p≤r*y)
    (Nat.mul_le_mul_right (r*y) (by omega : q≤r*y))
  rw [←Nat.mul_assoc (r*y)] at hc'
  have he := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans hc' hb)) hh
  have hf := Nat.mul_le_mul_left (Q 2 (15*x)) he
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hf
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left _ (h.tie_fifteen_shift ht hx hn))))

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_fifteen_wide
#print axioms A211384Rounding.Prior.tie_fifteen_large
