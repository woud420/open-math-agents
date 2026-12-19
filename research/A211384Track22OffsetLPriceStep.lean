import A211384Track22OffsetLExponent

/-!
# A small rough jump bounds all subsequent relative jumps between multiples
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem OffsetFlat.price_step (h : OffsetFlat z w) (hn : Prior n)
    (hz : 3≤z) (ht : 1<t) (ho : ¬2∣t) (hk : t=k*z+1)
    (hb : 3*t*z≤b) (hw : 576*b^5≤w) (hl : w*z<n)
    (hs : Q 3 z * (a t-a (t-1)) ≤ a (t-1)) (hi : t≤i) (hu : i<3*t) :
    Q 3 z * (a ((i+1)*z) - a (i*z)) < a ((i+1)*z) := by
  have hx := Nat.mul_le_mul_right z (by omega : i+1 ≤ 3*t)
  have hy := Nat.mul_le_mul_right z (by omega : i ≤ 3*t)
  have hv := Nat.le_mul_of_pos_right (3*t) (by omega : 0<z)
  have hd := Nat.le_mul_of_pos_left z (by omega : 0<i)
  have hg : 0<k := Nat.pos_of_mul_pos_right (by omega : 0<k*z)
  have he : (i+1)*z*(k*z)<i*z*t := by
    rw [Nat.mul_right_comm (i+1) z (k*z),Nat.mul_right_comm i z t]
    apply Nat.mul_lt_mul_of_pos_right _ (by omega)
    rw [hk,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega
  have hm := h.compare hn (by omega) (by omega : 0<i+1) hg (by omega : 1<i*z)
    ht (by omega) (by omega) (by omega) (by omega) he hw hl (.inl ho)
  rw [show k*z=t-1 by omega] at hm
  have ha := term_mono (Nat.sub_le t 1)
  have hj := Nat.mul_lt_mul_of_pos_left hm (q_pos (by decide : 0<3) (by omega : 0<z))
  rw [Nat.mul_sub] at hs
  rw [Nat.mul_left_comm (Q ..) (a (i*z))] at hj
  have hu' := Nat.lt_of_lt_of_le hj (Nat.mul_le_mul_left _
    (by omega : Q 3 z*a t≤Q 3 z*a (t-1)+a (t-1)))
  rw [Nat.mul_add,Nat.mul_left_comm (a (i*z)) (Q ..),←Nat.mul_assoc,
    ←Nat.mul_assoc (Q ..)] at hu'
  apply Nat.lt_of_mul_lt_mul_right (a:=a (t-1))
  rw [Nat.mul_sub,Nat.sub_mul]
  have hc := Nat.mul_le_mul_right (a (t-1)) (term_mono (Nat.mul_le_mul_right z
    (Nat.le_succ i)))
  have hh := Nat.mul_pos (positive (Nat.mul_pos (Nat.succ_pos i) (by omega : 0<z)))
    (positive (by omega : 0<t-1))
  change a (i*z)*a (t-1) ≤ a ((i+1)*z)*a (t-1) at hc
  change 0<a ((i+1)*z)*a (t-1) at hh
  omega
end A211384Rounding
#print axioms A211384Rounding.OffsetFlat.price_step
