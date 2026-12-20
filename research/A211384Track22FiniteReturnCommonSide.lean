import A211384Track22FiniteReturnCommon

/-!
# The cost of a single nontrivial common contribution
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_six_cut (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hu : u∈z.primeFactors) : 6≤a (z/u) := by
  obtain ⟨hm,hd,_⟩ := Nat.mem_primeFactors.mp hu
  have hx := (tie_mass_div hu).1
  have he := Nat.mul_div_cancel' hd
  have hx' : 1<z/u := by
    by_contra! ha
    rw [show z/u=1 by omega,Nat.mul_one] at he
    exact hc (he ▸ hm)
  have ha : ¬IsPrime (z/u) := by
    intro hm'
    have hh : Peak p q (u*(z/u)) := by rwa [he]
    exact hh.step_loss (by omega) (prime_iff.mpr hm) hm' (b:=a (z-1)+2) (by omega)
      (by rwa [he]) (by rwa [he])
  have h₂ : z/u≠2 := fun h₂=>ha (by rw [h₂];exact twoPrime)
  have h₃ : z/u≠3 := fun h₃=>ha (by rw [h₃];exact threePrime)
  rw [←show a 4=6 by decide];exact term_mono (by omega)

theorem return_common_side (hp : 1<p) (hq : 1<q) (hr : r∈z.primeFactors)
    (hs : s∈z.primeFactors) (hh : 1<jointCell p q z r s) (hl : ReturnRough p z 1) :
    p<r ∧ jointCell p q z r s∣Q p (z/r) := by
  have hi := Nat.zero_lt_of_lt hp
  have hj := Nat.zero_lt_of_lt hq
  have he := Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hr).2.1
  have hx := (tie_mass_div hr).1
  have hv : jointCell p q z r s∣spanRisePart p z r := Nat.dvd_trans (joint_cell_dvd hi hj hr hs)
    (residual_dvd ..)
  have hn : r≠p := by
    rintro rfl
    rw [spanRisePart,he,residual,Nat.gcd_self,Nat.div_self (positive (lt_of_lt_of_eq (Nat.mul_pos hi hx) he))] at hv
    have := Nat.le_of_dvd (by decide : 0<1) hv
    omega
  have hu := hl r hr hn
  simp only [ne_eq,not_true_eq_false,and_false,if_false,Nat.pow_one] at hu
  refine ⟨hu,Nat.dvd_trans hv ?_⟩
  apply (residual_spec (positive (Nat.mul_pos (by omega : 0<p) hx))).mpr
  rw [←quot p (z/r)]
  exact Nat.mul_dvd_mul_left _ (divides (joint_index hr).2.2)

theorem return_cut_bill (hr : r∈z.primeFactors) (hl : p<r)
    (hx : 6≤a (z/r)) (hp : 0<p) (hd : s∣Q p (z/r)) :
    6*s≤a (z-1) := by
  have hw := Nat.mul_lt_mul_of_pos_right hl (tie_mass_div hr).1
  rw [Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hr).2.1] at hw
  rw [Nat.mul_comm]
  exact le_trans (Nat.mul_le_mul (Nat.le_of_dvd (q_pos hp (tie_mass_div hr).1) hd) hx)
    (by rw [quot];exact term_mono (by omega))

end A211384Rounding
#print axioms A211384Rounding.Peak.return_six_cut
#print axioms A211384Rounding.return_common_side
#print axioms A211384Rounding.return_cut_bill
