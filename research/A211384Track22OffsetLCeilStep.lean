import A211384Track22OffsetLCeiling

/-!
# Large gaps below the tripling cap propagate backwards
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem TripleCap.propagate (h : TripleCap r w) (hn : Prior n)
    (hz : 1<z) (hr : Q 3 z=r) (hi : 0<i) (hb : (i+1)*z≤b)
    (hw : 576*b^5≤w) (hl : w<n)
    (hk : a (i*z)≤r*(a ((i+1)*z)-a (i*z))) (hj : 0<j) (hu : j≤i) :
    a (j*z)≤r*(a ((j+1)*z)-a (j*z)) := by
  by_cases he : j=i
  · exact he.symm ▸ hk
  have h₁ := Nat.mul_le_mul_right z (by omega : i≤i+1)
  have h₂ := Nat.mul_le_mul_right z hu
  have h₃ := Nat.mul_le_mul_right z (by omega : j+1≤i)
  have h₄ := Nat.le_mul_of_pos_left z hj
  have h₅ := Nat.le_mul_of_pos_left z (by omega : 0<j+1)
  have hp : (i+1)*z*(j*z)<(j+1)*z*(i*z) := by
    rw [Nat.mul_mul_mul_comm (i+1),Nat.mul_mul_mul_comm (j+1)]
    apply Nat.mul_lt_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.one_mul,Nat.mul_comm i j]
    omega
  have ha := h.same hn hz hr (by omega : 0<i+1) hb hw hl
  have hc := h.same hn hz hr hj (by omega : j*z≤b) hw hl
  have hg := h.order hn (by omega) (by omega) (by omega) (by omega)
    hb (by omega) (by omega) (by omega) hp hw hl ha hc
  have hh := Nat.mul_le_mul_right (a (j*z)) hk
  have hr' := q_pos (by decide : 0<3) (by omega : 0<z)
  have hv := Nat.mul_lt_mul_of_pos_left hg (by omega : 0<r)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<i*z))
  rw [Nat.mul_sub,Nat.sub_mul]
  rw [Nat.mul_sub,Nat.sub_mul] at hh
  rw [←Nat.mul_assoc,←Nat.mul_assoc r] at hv
  rw [Nat.mul_right_comm r (a (i*z)),Nat.mul_comm (a (i*z)) (a (j*z))] at hh
  omega

theorem TripleCap.summation (h : TripleCap r w) (hn : Prior n)
    (hz : 1<z) (hr : Q 3 z=r) (hi : 0<i) (hb : (i+1)*z≤b)
    (hw : 576*b^5≤w) (hl : w<n) (hk : a (i*z)≤r*(a ((i+1)*z)-a (i*z)))
    (hj : 0<j) (hu : j+k≤i+1) :
    k*a (j*z) ≤ r*(a ((j+k)*z)-a (j*z)) := by
  induction k with
  | zero => rw [Nat.zero_mul];exact Nat.zero_le _
  | succ k ih =>
    have ha := h.propagate hn hz hr hi hb hw hl hk (by omega : 0<j+k) (by omega)
    have hx := ih (by omega)
    have ht := term_mono (Nat.mul_le_mul_right z (by omega : j≤j+k))
    have hm := Nat.mul_le_mul_left r ht
    have hv := Nat.mul_le_mul_left r
      (term_mono (Nat.mul_le_mul_right z (by omega : j+k≤j+k+1)))
    rw [Nat.mul_sub] at ha hx
    rw [Nat.mul_sub,Nat.succ_mul,show j+(k+1)=j+k+1 by omega]
    omega

end A211384Rounding
#print axioms A211384Rounding.TripleCap.propagate
#print axioms A211384Rounding.TripleCap.summation
