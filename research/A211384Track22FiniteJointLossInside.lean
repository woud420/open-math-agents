import A211384Track22FiniteJointLossWall

/-!
# The uncovered part from near deletions uses distinct blocks and distinct side primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointInsidePairs (p q z : Nat) :=
  (z.primeFactors ×ˢ z.primeFactors).filter
    (fun v=>p≠q ∧ v.1≠p ∧ v.2≠q ∧ v.1≠v.2 ∧
      jointBlock z v.1≤jointWall p z ∧ jointBlock z v.2≤jointWall q z)

def jointInside (p q z : Nat) :=
  (jointInsidePairs p q z).lcm (fun v=>jointBlockCell p q z v.1 v.2)

theorem joint_inside_dvd (hp : 0<p) (hq : 0<q) :
    jointInside p q z∣requirement p q z := by
  apply Finset.lcm_dvd
  rintro ⟨r,s⟩ hrs
  obtain ⟨hr,hs⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hrs).1
  exact joint_block_cell_need hp hq hr hs

theorem joint_inside_pos (hp : 0<p) (hq : 0<q) (hz : 0<z) :
    0<jointInside p q z :=
  Nat.pos_of_dvd_of_pos (joint_inside_dvd hp hq) (requirement_pos hp hq hz)

theorem joint_outside_dvd (hp : 1<p) (hq : 0<q)
    (hr : r∈z.primeFactors) (hs : s∈z.primeFactors)
    (hh : jointWall p z<jointBlock z r) :
    jointBlockCell p q z r s∣jointOutside p z :=
  Nat.dvd_trans (joint_block_cell_step hp hq hr hs)
    (Finset.dvd_prod_of_mem (fun r=>Q p (z/jointBlock z r))
      (Finset.mem_filter.mpr ⟨hr,hh⟩))

theorem joint_inside_mem' (v : Nat × Nat) (hrs : v∈jointInsidePairs p q z) :
    jointBlockCell p q z v.1 v.2 ∣ jointInside p q z := by
  unfold jointInside
  exact Finset.dvd_lcm (f:=fun v : Nat × Nat=>jointBlockCell p q z v.1 v.2) hrs

theorem joint_inside_mem (hrs : (r,s)∈jointInsidePairs p q z) :
    jointBlockCell p q z r s ∣ jointInside p q z :=
  joint_inside_mem' (r,s) hrs

theorem joint_inside_charge (hp : 1<p) (hq : 1<q) (he : p≠q)
    (hr : r∈z.primeFactors) (hs : s∈z.primeFactors)
    (hu : r≠s) (hv : r≠p) (hw : s≠q) :
    jointBlockCell p q z r s∣jointOutside p z*jointOutside q z*jointInside p q z := by
  rcases lt_or_ge (jointWall p z) (jointBlock z r) with hx|hx
  · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd
      (joint_outside_dvd (z:=z) (p:=p) (q:=q) (r:=r) (s:=s) hp (Nat.zero_lt_of_lt hq) hr hs hx) _) _
  rcases lt_or_ge (jointWall q z) (jointBlock z s) with hy|hy
  · refine Nat.dvd_trans (dvd_of_eq (joint_cell_swap p q z (jointBlock z r) (jointBlock z s))) ?_
    change jointBlockCell q p z s r∣_
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd
      (joint_outside_dvd (z:=z) (p:=q) (q:=p) (r:=s) (s:=r) hq (Nat.zero_lt_of_lt hp) hs hr hy) _) _
  refine Nat.dvd_mul_left_of_dvd ?_ _
  apply joint_inside_mem
  exact (show (r,s)∈jointInsidePairs p q z from Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hr,hs⟩,he,hv,hw,hu,hx,hy⟩)

end A211384Rounding
#print axioms A211384Rounding.joint_inside_dvd
#print axioms A211384Rounding.joint_inside_pos
#print axioms A211384Rounding.joint_outside_dvd
#print axioms A211384Rounding.joint_inside_charge
