import A211384Track22FiniteReturnShape

/-!
# An adjusted grid for the deletion immediately above twice the multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_shape_indices (hp : 5≤p) (hz : 4*(p*p)≤z)
    (hs : 2*p<s) (hd : r∣z) :
    let i := (z-1)/(2*(p-2))
    1< i ∧ z/(p-1)+1≤2*i ∧ 2*((p-2)*i)<z ∧ p*(z/s)≤(p-2)*i ∧ (r≤2*p-4 → i≤z/r) := by
  let j := 2*(p-2)
  let i := (z-1)/j
  have hj : 0<j ∧ j+4=2*p := by unfold j;omega
  have hv : j*i<z ∧ z≤j*i+j := by
    have := Nat.div_add_mod (z-1) j
    have := Nat.mod_lt (z-1) hj.1
    have := Nat.le_mul_of_pos_left p (by omega : 0<p)
    unfold i;omega
  have hi : j< i := by
    have : j*j.succ<z := by
      rw [show 4*(p*p)=2*p*(2*p) by ring] at hz
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_le_of_lt (by omega : j≤2*p)
        (by omega : j+1<2*p) (by omega)) hz
    exact (Nat.le_div_iff_mul_le hj.1).mpr (by rw [Nat.mul_comm];omega)
  have hm : j*i=2*((p-2)*i) := Nat.mul_assoc ..
  refine ⟨by change 1< i;omega,?_,by change 2*((p-2)*i)<z;omega,?_,?_⟩
  · have h₁ : 2*i*(p-1)=j*i+2*i := by
      rw [Nat.mul_right_comm,show 2*(p-1)=j+2 by omega,Nat.add_mul]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0<p-1)).mpr (by change z<2*i*(p-1);omega)
  · have ha := Nat.mul_div_le z s
    have hb := Nat.mul_le_mul_right (z/s) hs
    rw [Nat.succ_mul,Nat.mul_assoc] at hb
    change p*(z/s)≤(p-2)*i
    by_cases ht : j≤z/s
    · omega
    have h₁ := Nat.mul_le_mul_left (2*p) (by omega : z/s≤2*p-4)
    rw [Nat.mul_assoc] at h₁
    have h₂ : 2*p*(2*p-4) + 8*p = 4*(p*p) := by
      rw [show 8*p=2*p*4 by ring,←Nat.mul_add,Nat.sub_add_cancel (by omega)]
      ring
    omega
  intro hr'
  change i≤z/r
  apply (Nat.le_div_iff_mul_le (Nat.pos_of_dvd_of_pos hd (by omega))).mpr
  rw [Nat.mul_comm]
  exact le_trans (Nat.mul_le_mul_right _ (by omega : r≤j)) hv.1.le

end A211384Rounding
#print axioms A211384Rounding.return_shape_indices
