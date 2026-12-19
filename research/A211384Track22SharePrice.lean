import A211384Track22JointBounds
import A211384Track22OffsetLTogether

/-!
# A small relative loss bounds each burden under the shared estimate
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Crossing.share_price (h : Crossing p q z)
    (hs : share p q z (a (z-1)+2))
    (hb : (G p q z-T p q z)*b≤G p q z) :
    b*K p z≤Q p (z-1) := by
  have hz := h.hz
  have hv := positive (Nat.mul_pos (by have := h.hq;omega : 0<q) (by omega : 0<z-1))
  have hu := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) hs
  have hi := Nat.le_trans (Nat.mul_le_mul_left b hu) (by
    rw [←Nat.mul_assoc,Nat.mul_comm b]
    exact Nat.mul_le_mul_right _ hb)
  rw [Nat.mul_left_comm b] at hi
  have he := Nat.le_of_mul_le_mul_right
    (by rw [Nat.mul_assoc];exact Nat.le_of_mul_le_mul_left hi h.gpos :
     b*burden p z (a (z-1)+2)*a (q*(z-1))≤a (p*(z-1))*a (q*(z-1))) hv
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z-1))
  rw [Nat.mul_assoc,quot]
  exact Nat.le_trans (Nat.mul_le_mul_left _
    (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right (a (z-1)) 2))
      (Nat.le_add_left _ _))) he

theorem Crossing.price_failure (h : Crossing p q z)
    (hs : share p q z (a (z-1)+2))
    (hb : (G p q z-H p q z)*b≤G p q z)
    (hx : a z≤b*a (z-1)) :
    (∀ d, 0<d → ¬(test p q z).fits (proposal a z d z)) ∧ a z=a (z-1)+1 := by
  apply h.one_side hs
  rintro ⟨he,_⟩
  have hz := h.hz
  have hp := h.hp
  have ht := top_bound hp h.hq hz h.drop
  have hv := h.share_price hs (Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left ht _)) hb)
  have hw := Nat.mul_le_mul_right (a (z-1)) hv
  rw [Nat.mul_comm b, Nat.mul_assoc,quot] at hw
  have hi := Nat.le_trans (Nat.mul_le_mul_left (K p z) hx) hw
  rw [pitch hp (by omega),←he] at hi
  have := gap (Nat.mul_le_mul_left p (Nat.sub_le z 1))
  rw [Nat.mul_sub,Nat.mul_one] at hi this
  have := Nat.le_mul_of_pos_right p (by omega : 0<z)
  omega

theorem Peak.offset_price (h : Peak p q z) (hz : 3≤z) (hk : 1<k)
    (ht : t=k*z+1) (hp : 6*k*t≤p) (hq : 4*k*(z*t)≤q)
    (hd : b*(a t-a (t-1))≤a (t-1)) :
    (G p q z-H p q z)*b<G p q z := by
  have hv := (h.offset_large hz hk ht hp hq).1
  by_cases hb : b=0
  · rw [hb,Nat.mul_zero]
    exact (h.crossing hz).gpos
  have hi := Nat.mul_lt_mul_of_pos_right hv (by omega : 0<b)
  rw [show t-1=k*z by omega] at hd
  rw [Nat.mul_right_comm (G ..-H ..),Nat.mul_assoc (G ..),Nat.mul_comm (a t-a (k*z)) b] at hi
  have hu := term_mono (by omega : k*z≤t)
  exact Nat.lt_of_mul_lt_mul_right
    (Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ (Nat.le_trans hd hu)))

end A211384Rounding
#print axioms A211384Rounding.Crossing.share_price
#print axioms A211384Rounding.Crossing.price_failure
#print axioms A211384Rounding.Peak.offset_price
