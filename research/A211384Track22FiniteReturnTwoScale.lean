import A211384Track22FiniteReturnDouble

/-!
# Pairing two earlier quotients with interpolation just below the odd multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_scale_indices (hp : 5≤p) (hz : 4*(p*p)≤z) (hs : 2*p+3≤s) :
    let i := z/(2*p-3)+1
    let d := z/(p-1)+1
    1< i ∧ d≤2*i ∧ 2*((p-2)*i)<z ∧ p*(z/s)≤(p-2)*i := by
  let i := z/(2*p-3)+1
  have he := Nat.mul_div_le z (2*p-3)
  have hh := Nat.div_add_mod z (2*p-3)
  have ht := Nat.mod_lt z (by omega : 0<2*p-3)
  have hv : z<(2*p-3)*i ∧ (2*p-3)*i≤z+(2*p-3) := by
    unfold i
    rw [Nat.mul_succ];omega
  have hw : (2*p-3)*(2*p-3)≤z := by
    apply le_trans (Nat.mul_le_mul (show 2*p-3≤2*p by omega) (Nat.sub_le (2*p) 3))
    rwa [show 2*p*(2*p)=4*(p*p) by ring]
  have hi : 2*p-3< i := Nat.lt_succ_of_le
    ((Nat.le_div_iff_mul_le (by omega : 0<2*p-3)).mpr hw)
  refine ⟨by omega,?_,?_,?_⟩
  · have h₁ := Nat.mul_le_mul_right i (show 2*p-3≤2*(p-1) by omega)
    rw [Nat.mul_right_comm] at h₁
    exact (Nat.div_lt_iff_lt_mul (by omega : 0<p-1)).mpr (lt_of_lt_of_le hv.1 h₁)
  · have h₁ : (2*p-3)*i=2*((p-2)*i)+i := by
      rw [show 2*p-3=2*(p-2)+1 by omega,Nat.succ_mul,Nat.mul_assoc]
    change 2*((p-2)*i)<z
    omega
  have h₁ : p*(2*p-3)≤(p-2)*s := by
    apply le_trans _ (Nat.mul_le_mul_left _ hs)
    obtain ⟨w,hw'⟩ := Nat.exists_eq_add_of_le hp
    rw [hw',show 5+w-2=3+w by omega,show 2*(5+w)-3=7+2*w by omega]
    nlinarith
  apply Nat.le_of_mul_le_mul_left _ (show 0<2*p-3 by omega)
  rw [←Nat.mul_assoc,Nat.mul_comm _ p,Nat.mul_left_comm _ (p-2)]
  apply le_trans (Nat.mul_le_mul_right _ h₁)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (le_trans (Nat.mul_div_le _ _) hv.1.le)

end A211384Rounding
#print axioms A211384Rounding.return_scale_indices
