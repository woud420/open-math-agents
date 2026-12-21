import A211384Track22FiniteJointLossMildGapProd

/-!
# An unconditional cap for a pair of rows below twice z
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem JointOrbit.mild_gap_pair_top (o : JointOrbit z p r s t u v)
    (hq : 0<q) (he : q≤s) :
    (∏ r∈z.primeFactors,jointMildGapTerm q z r)≤a (z-1)^4*a (q*(z/p))^2 := by
  have hr := o.hr
  have hs := o.hs
  have ht := o.ht
  have hu := o.hu
  have hv := o.hv
  rw [o.hset]
  repeat rw [Finset.prod_insert (by simp;omega)]
  rw [Finset.prod_singleton]
  have h₁ := Nat.mul_le_mul (joint_mild_gap_top o.fp (le_refl _) hq)
    (joint_mild_gap_top o.fp hr.le hq)
  have h₂ := Nat.mul_le_mul (joint_mild_gap_term o.fs he)
    (joint_mild_gap_term o.ft (by omega : q≤t))
  have h₃ := Nat.mul_le_mul (joint_mild_gap_term o.fu (by omega : q≤u))
    (joint_mild_gap_term o.fv (by omega : q≤v))
  exact le_trans (le_of_eq (by ac_rfl)) (le_trans (Nat.mul_le_mul h₁
    (Nat.mul_le_mul h₂ h₃)) (le_of_eq (by ring)))

theorem joint_mild_gap_large (hz : 2869≤z) : 1008≤a (Nat.sqrt z) := by
  have h₁ := Nat.le_sqrt.mpr (by omega : 53*53≤z)
  exact le_trans (by decide +kernel : 1008≤a 53) (term_mono h₁)

theorem Peak.joint_mild_gap_high (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (o : JointOrbit z p r s t u v) (hc : z.primeFactors.card=6)
    (hq : 31≤q) (he : q≤s) (hp : q<2*p) : False := by
  have hr := o.hr
  have h₀ := (h.high_slot (by omega) hs hf hh).1
  obtain ⟨hm,_,ha⟩ := h.step_resets (by omega) (by omega) hs hf
  have h₁ := h.joint_mild_gap_prod hz hm ha hc
  have h₂ := o.mild_gap_pair_top (by omega : 0<q) he
  have h₃ := Nat.mul_div_cancel' (joint_orbit_factor o.fp).dvd
  have hx : 0<z/p := joint_hept_pos o.fp
  have h₄ := Nat.mul_le_mul_right (z/p) (show q+1≤2*p by omega)
  rw [Nat.succ_mul,Nat.mul_assoc,h₃] at h₄
  have h₅ := Nat.le_mul_of_pos_right q hx
  have h₆ : 4≤z/p := by
    obtain ⟨x,hx,hz⟩ := o.decomp
    have h₁ := Nat.mul_left_cancel (by omega : 0<p) (h₃.trans hz)
    rw [h₁]
    exact le_trans (by omega : 4≤r)
      (Nat.le_mul_of_pos_right _ (by
        have := o.hs
        have := o.ht
        have := o.hu
        have := o.hv
        repeat' first| apply Nat.mul_pos | omega))
  exact Nat.not_lt_of_ge (le_trans (le_trans (le_of_eq (by ac_rfl))
    (Nat.mul_le_mul_left _ (joint_mild_gap_large h₀))) (le_trans h₁ h₂))
    (h.joint_mild_gap_hold hz hs hf hh hd hq (by omega) (by omega))

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_mild_gap_high
