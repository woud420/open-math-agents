import A211384Track22JointOdd

/-!
# An explicit distance cutoff for two close odd divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.joint_ceiling (h : Prior n) (hx : 0<x) (hy : y≤2*x)
    (hn : 2*y<n) (hx' : Q 2 x≤b) (hy' : Q 2 y≤c)
    (hd : 1<d) (hl : x+2*d≤y+1) : Q 2 d≤c*b := by
  obtain ⟨k,hk,ho,hh,he⟩ := odd_above (by omega : 0<d) hx
  exact Nat.le_trans (h.scale twoPrime hd hk (.inr ho) (by omega))
    (low_middle hx hy hh (by omega) hx' hy')

theorem Peak.joint_distance (h : Peak 2 q z) (hr : ¬2∣r) (hs : ¬2∣s)
    (hu : z=r*u) (hv : z=s*v) (hl : r<s) (hh : s≤2*r)
    (hd : 1<d) (hb : Q 2 z*Q 2 z<Q 2 d) :
    q*(u-v)+1<2*d := by
  have hz := h.base
  have hp := Nat.pos_of_mul_pos_left (by omega : 0<r*u)
  have hv' := Nat.pos_of_mul_pos_left (by omega : 0<s*v)
  have hq := h.pair.right.large
  have hi : v<u := by
    apply Nat.lt_of_mul_lt_mul_left (a:=r)
    exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hl hv') (hv.symm.trans hu)
  have hm : u≤2*v := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<r)
    rw [Nat.mul_left_comm r 2 v,←Nat.mul_assoc 2 r,←hu,hv]
    exact Nat.mul_le_mul_right _ hh
  have ht := Nat.mul_le_mul_left q hm
  rw [Nat.mul_left_comm q 2 v] at ht
  obtain ⟨hn,ha⟩ := h.joint_low (by omega) hr hu
  obtain ⟨_,hc⟩ := h.joint_low (by omega) hs hv
  apply Nat.lt_of_not_ge
  rw [Nat.mul_sub]
  intro he
  have hi' := Nat.mul_lt_mul_of_pos_left hi (by omega : 0<q)
  exact Nat.not_le_of_lt hb (h.before.joint_ceiling (Nat.mul_pos (by omega) hv')
    ht hn hc ha hd (by omega))

theorem Peak.joint_ceiling (h : Peak 2 q z) (hd : 1<d) (hb : Q 2 z*Q 2 z<Q 2 d)
    (hq : 2*d≤q+1) : JointSparse z := by
  rintro r s ⟨u,hu⟩ ⟨v,hv⟩ hr hs hl
  apply Nat.lt_of_not_ge
  intro hh
  have hi := h.joint_distance hr hs hu hv hl hh hd hb
  have hz := h.base
  have hv' := Nat.pos_of_mul_pos_left (by omega : 0<s*v)
  have he : v<u := by
    apply Nat.lt_of_mul_lt_mul_left (a:=r)
    exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hl hv') (hv.symm.trans hu)
  have := Nat.le_mul_of_pos_right q (by omega : 0<u-v)
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_ceiling
#print axioms A211384Rounding.Peak.joint_distance
#print axioms A211384Rounding.Peak.joint_ceiling
