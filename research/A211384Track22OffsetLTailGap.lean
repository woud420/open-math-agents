import A211384Track22OffsetLTelescope

/-!
# Two adjacent odd anchors force exact agreement at every intervening term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem OffsetFlat.price_two (h : OffsetFlat z w) (hn : Prior n)
    (hz : 3≤z) (ht : 1<t) (ho : ¬2∣t) (hk : t=k*z+1)
    (hi : 2*t≤i) (hb : (i+2)*z≤b) (hw : 576*b^5≤w) (hl : w*z<n)
    (hs : Q 3 z * (a t-a (t-1)) ≤ a (t-1)) :
    Q 3 z * (a ((i+2)*z) - a (i*z)) < a (i*z) := by
  have hy := Nat.mul_le_mul_right z (by omega : i≤i+2)
  have hv := Nat.le_mul_of_pos_right (i+2) (by omega : 0<z)
  have hd := Nat.le_mul_of_pos_left z (by omega : 0<i)
  have hg : 0<k := Nat.pos_of_mul_pos_right (by omega : 0<k*z)
  have he : (i+2)*z*(k*z)<i*z*t := by
    rw [Nat.mul_right_comm (i+2) z (k*z),Nat.mul_right_comm i z t]
    apply Nat.mul_lt_mul_of_pos_right _ (by omega)
    rw [hk,Nat.mul_add,Nat.add_mul,Nat.mul_one]
    omega
  have hm := h.compare hn (by omega) (by omega : 0<i+2) hg (by omega : 1<i*z)
    ht (by omega) (by omega) (by omega) (by omega) he hw hl (.inl ho)
  rw [show k*z=t-1 by omega] at hm
  have hj := Nat.mul_lt_mul_of_pos_left hm (q_pos (by decide : 0<3) (by omega : 0<z))
  rw [Nat.mul_sub] at hs
  rw [Nat.mul_left_comm (Q ..) (a (i*z))] at hj
  have hu' := Nat.lt_of_lt_of_le hj (Nat.mul_le_mul_left _
    (by omega : Q 3 z*a t≤Q 3 z*a (t-1)+a (t-1)))
  rw [Nat.mul_add,Nat.mul_left_comm (a (i*z)) (Q ..),←Nat.mul_assoc,
    ←Nat.mul_assoc (Q ..)] at hu'
  apply Nat.lt_of_mul_lt_mul_right (a:=a (t-1))
  rw [Nat.mul_sub,Nat.sub_mul]
  have hh := Nat.mul_pos (positive (by omega : 0<i*z))
    (positive (by omega : 0<t-1))
  omega

theorem offset_squeeze (hi : i≤x) (hj : x≤j)
    (hi' : Q d i=r) (hj' : Q d j=r)
    (hs : r*(a j-a i)<a i) : Q d x=r := by
  have h₁ := term_mono (Nat.mul_le_mul_left d hi)
  have h₂ := term_mono (Nat.mul_le_mul_left d hj)
  rw [←quot,hi',←quot d x] at h₁
  rw [←quot,←quot d j,hj'] at h₂
  have hh := term_mono hi
  have ha := Nat.mul_le_mul_left r (term_mono hi)
  have hb := Nat.mul_le_mul_left r (term_mono hj)
  rw [Nat.mul_sub] at hs
  by_cases he : Q d x=r
  · exact he
  rcases Nat.lt_or_gt_of_ne he with hu|hu
  · have hv := Nat.mul_le_mul_right (a x) (show Q d x+1≤r by omega)
    rw [Nat.add_mul,Nat.one_mul] at hv
    omega
  have hv := Nat.mul_le_mul_right (a x) (show r+1≤Q d x by omega)
  rw [Nat.add_mul,Nat.one_mul] at hv
  omega

end A211384Rounding
#print axioms A211384Rounding.OffsetFlat.price_two
#print axioms A211384Rounding.offset_squeeze
