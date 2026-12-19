import A211384Track22OffsetKRatio

/-!
# Prime progression bounds from strict growth along tripling
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem StrictBefore.offset_rise (h : StrictBefore n) (hz : 3≤z) (hk : 1<k)
    (hn : k*(3*z)<n) : Q k z<Q k (3*z) := by
  obtain ⟨r,hr,c,he⟩ := prime_factor hk
  subst k
  have hh := hr.large
  have hc := Nat.pos_of_mul_pos_left (by omega : 0<r*c)
  have hx : 1<r*z := Nat.lt_trans (by omega) (lt_index hh (by omega))
  have hv := Nat.mul_le_mul_right (3*z) (Nat.le_mul_of_pos_right r hc)
  have hy := Nat.mul_le_mul_right (3*z) (show 2≤r by omega)
  have hi := h r 3 z ⟨hr,threePrime,.inr (by decide)⟩ (by omega)
    (by rw [Nat.mul_assoc];omega) (by rw [Nat.mul_assoc];omega)
  have he : c*(3*(r*z))=r*c*(3*z) := by ac_rfl
  have hj := h.prior.row hc (by decide : 0<3) hx (.inr (by decide)) (by rw [he];exact hn)
  have h₁ := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hj)
    (Nat.mul_lt_mul_of_pos_left hi (q_pos hc (by omega : 0<3*(r*z))))
  rw [Nat.mul_comm r c,q_mul (by omega : 0<r) (by omega : 0<z),
    q_mul (by omega : 0<r) (by omega : 0<3*z),Nat.mul_left_comm r 3]
  exact h₁

theorem StrictBefore.offset_chain (h : StrictBefore n) (hz : 3≤z) (hk : 1<k)
    (hn : k*(3^b*z)<n) : Q k z+b≤Q k (3^b*z) := by
  induction b with
  | zero => rw [Nat.pow_zero,Nat.one_mul,Nat.add_zero]; exact Nat.le_refl _
  | succ b ih =>
    rw [Nat.pow_succ',Nat.mul_assoc 3] at hn ⊢
    have h₁ := Nat.le_mul_of_pos_left z (Nat.pow_pos (by decide : 0<3) (n:=b))
    have h₂ := Nat.mul_le_mul_left k (show 3^b*z≤3*(3^b*z) by omega)
    have := ih (by omega)
    have := h.offset_rise (by omega : 3≤3^b*z) hk hn
    omega

theorem offset_fits (hz : 1<z) (hk : 1<k) (hd : 1<d) (ht : t=k*z+1)
    (hp : 6*k*t≤p) (hq : 4*k*(d*t)≤q) : k*d<p*q*z := by
  obtain ⟨u,w,hu,_,hw,_,_,_,hn⟩ := offset_place hz hk hd ht hp hq
  have hb := Nat.lt_trans hz (lt_index hk (by omega : 0<z))
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k (Nat.le_trans
    (Nat.le_mul_of_pos_right d (by omega : 0<t))
    (Nat.le_trans (Nat.le_mul_of_pos_left _ hw) (Nat.le_mul_of_pos_left _ hu)))) hn

theorem FirstWeak.offset_cost (h : FirstWeak p q z) (hz : 3≤z) (hk : 1<k)
    (ht : t=k*z+1) (hp : 6*k*t≤p) (hq : 4*k*((3^b*z)*t)≤q) :
    a (k*z)+b*a z<a t ∧ b*a z<modulus t := by
  have hi := Nat.le_mul_of_pos_left z (Nat.pow_pos (by decide : 0<3) (n:=b))
  have hv := offset_fits h.base hk (by omega : 1<3^b*z) ht hp hq
  exact h.before.prior.offset_jump h.base hk (by omega) ht hp hq h.weak
    (h.before.offset_chain hz hk hv)

end A211384Rounding
#print axioms A211384Rounding.StrictBefore.offset_rise
#print axioms A211384Rounding.StrictBefore.offset_chain
#print axioms A211384Rounding.offset_fits
#print axioms A211384Rounding.FirstWeak.offset_cost
