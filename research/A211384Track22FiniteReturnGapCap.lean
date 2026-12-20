import A211384Track22FiniteReturnRatioCap
import A211384Track22FiniteTieSupplyRatio

/-!
# A prime removal paying most of the predecessor caps every early doubling quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def returnRange (z b : Nat) : Nat := b^((1+((30*b).log2+2)^5)*(2*(20*dilationDepth z+1)))

theorem Peak.return_gap_cap (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hk : Q p z≤b*spanRisePart p z r) (hr : r∈z.primeFactors) (hp : p<r) (hl : a (z-1)<b*spanRisePart p z r) :
    a (z/r)<b ∧ TriplingCap z (b*Q 30 (z/r)) := by
  have hi := h.pair.left.large
  have hj := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt hi) (Nat.zero_lt_of_lt hj))
  have ha := h.before.return_charge_single h.pair.left hz hn hc
    (Finset.mem_erase.mpr ⟨hp.ne',hr⟩) (k:=1) (by simp [hp])
  rw [Nat.pow_one,Nat.mul_comm] at ha
  have hb := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt ha hl)
  refine ⟨hb,?_⟩
  obtain ⟨hm,hd,_⟩ := Nat.mem_primeFactors.mp hr
  have hx := (tie_mass_div hr).1
  have hq : spanRisePart p z r≤Q p (z/r) := by
    apply Nat.le_of_dvd (q_pos (by omega) hx)
    apply (residual_spec (positive (Nat.mul_pos (by omega : 0<p) hx))).mpr
    rw [←quot p (z/r)]
    exact Nat.mul_dvd_mul_left _ (divides (Nat.div_dvd_of_dvd hd))
  have hv := lt_of_lt_of_le hl (Nat.mul_le_mul_left _ hq)
  have he := Nat.mul_div_cancel' hd
  have hh := Nat.mul_le_mul_right (z/r) hm.two_le
  by_cases hh' : p=2
  · rw [hh'] at hv
    have hk : a (z-1)<b*Q 30 (z/r) := lt_of_lt_of_le hv (Nat.mul_le_mul_left _
      (by have := quotient_spacing hx (by decide : 0<2) (by decide : 2≤30);omega))
    refine ⟨by omega,by have := above (by omega : 1<z-1);omega,?_⟩
    intro d hd' he'
    have hu := Nat.le_mul_of_pos_right (Q 2 d) (positive hd')
    rw [quot] at hu
    exact le_trans hu (le_trans (term_mono (by omega)) hk.le)
  exact h.return_ratio_cap (by omega) (by omega) hx (by omega)
    (Nat.dvd_trans (Nat.div_dvd_of_dvd hd) (Nat.dvd_mul_left ..))
    (le_trans hk (Nat.mul_le_mul_left _ hq))

theorem Peak.return_ratio_cost (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hk : Q p z≤b*spanRisePart p z r) (hr : r∈z.primeFactors)
    (hp : p<r) (hl : a (z-1)<b*spanRisePart p z r)
    (hd : 12≤dilationDepth z) : z<returnRange z b := by
  obtain ⟨hb,ht⟩ := h.return_gap_cap hz hc hk hr hp hl
  have hx := (tie_mass_div hr).1
  obtain ⟨hm,he,_⟩ := Nat.mem_primeFactors.mp hr
  have hv := Nat.mul_div_cancel' he
  have hx' : 1<z/r := by
    by_contra! ha
    rw [show z/r=1 by omega,Nat.mul_one] at hv
    exact hc (hv ▸ hm)
  have hu := above hx'
  have hi := tie_supply_halves (by omega : 1<30*(z/r)) hx'
    (by norm_num;omega : 30*(z/r)≤2^5*(z/r)) (by omega : 30*(z/r)≤30*b)
  have hj := Nat.le_mul_of_pos_right (Q 30 (z/r)) (positive hx)
  rw [quot] at hj
  unfold returnRange
  rw [Nat.pow_mul,Nat.pow_add,Nat.pow_one]
  exact lt_of_lt_of_le (ht.return_growth hd) (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left _ (le_trans hj (le_trans hi (Nat.pow_le_pow_left hb.le _)))) _)

end A211384Rounding
#print axioms A211384Rounding.Peak.return_gap_cap
#print axioms A211384Rounding.Peak.return_ratio_cost
