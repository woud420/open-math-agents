import A211384Track22FiniteJointLossCut

/-!
# Simultaneous bounds using both ridge factors and exchanged denominators of disjoint prime sets
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {e : Finset Nat}

def jointCutSide (p q z d : Nat) (e : Finset Nat) :=
  e.lcm fun r=>Nat.gcd (residual (spanRisePart p z r) d)
    (requirement p r (q*(z/r)))

theorem joint_cut_side_item (hp : 0<p) (hq : 0<q) (hr : r∈z.primeFactors)
    (hs : s∈z.primeFactors) (he : r∈e) (hd : riseZ p q z∣d) :
    jointNet p q z d r s ∣ jointCutSide p q z d e := by
  have hi := joint_index hr
  have hj := joint_index hs
  have hz := Nat.zero_lt_of_lt hi.2.1
  have hh := (Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hr).2.1).symm
  have hw := prime_cut_of_eq (prime_iff.mpr (Nat.mem_primeFactors.mp hr).1) hh hi
  have hx : lossDiv p q (z/r) ∣ riseZ p q z :=
    Finset.dvd_lcm ((prime_rows_iff hz).mpr hw)
  have hv : jointNet p q z d r s ∣ requirement p r (q*(z/r)) :=
    corner_take_two (joint_cell_pos hp hq hr hs)
      (corner_exchange_left hp hq hi.1 hj.1 hz hi.2.2 hj.2.2 hh) (Nat.dvd_trans hx hd)
  apply Nat.dvd_trans _ (Finset.dvd_lcm he)
  exact Nat.dvd_gcd (Nat.dvd_trans (joint_all_member hs) (joint_all_span hp hq hr)) hv

theorem joint_rise_z_swap (hp : 0<p) (hq : 0<q) (hz : 0<z) :
    riseZ p q z=riseZ q p z := by
  unfold riseZ debtLCM
  apply Nat.dvd_antisymm
  · apply Finset.lcm_mono_fun
    intro i hi
    rw [rise_symmetric hp hq ((prime_rows_iff hz).mp hi).1.1]
  apply Finset.lcm_mono_fun
  intro i hi
  rw [rise_symmetric hq hp ((prime_rows_iff hz).mp hi).1.1]

theorem joint_cut_side (hp : 0<p) (hq : 0<q) (hd : riseZ p q z∣d) :
    jointCut p q z d e ∣ Nat.gcd
      (jointCutSide p q z d (z.primeFactors.erase p ∩ e))
      (jointCutSide q p z d (z.primeFactors.erase q \ e)) := by
  apply Finset.lcm_dvd
  rintro ⟨r,s⟩ hrs
  obtain ⟨hr,hs,_⟩ := joint_cut_mem hrs
  obtain ⟨he,hf⟩ := Finset.mem_product.mp hrs
  have hz := Nat.zero_lt_of_lt (joint_index hr).2.1
  apply Nat.dvd_gcd (joint_cut_side_item hp hq hr hs he hd)
  rw [joint_net_swap]
  exact joint_cut_side_item hq hp hs hr hf (by rwa [joint_rise_z_swap hq hp hz])

end A211384Rounding
#print axioms A211384Rounding.joint_cut_side_item
#print axioms A211384Rounding.joint_rise_z_swap
#print axioms A211384Rounding.joint_cut_side
