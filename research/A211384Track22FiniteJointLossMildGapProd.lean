import A211384Track22FiniteJointLossMildGapHold

/-!
# An upper product retaining the equality row at q
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointMildGapTerm (q z r : Nat) := if q=r then a (z/r) else a (q*(z/r))

theorem Peak.joint_mild_gap_prod (h : Peak 2 q z) (hz : 27≤z)
    (hm : a z=modulus z) (ha : a (q*z)=modulus (q*z)) (hc : z.primeFactors.card=6) :
    a (q*z)*a (Nat.sqrt z)≤∏ r∈z.primeFactors,jointMildGapTerm q z r := by
  have hq := h.pair.right.large
  have hk := (Finset.prod_pos (s:=z.primeFactors.erase q)
    (f:=fun r=>Q q (z/r)) (fun r hr=>q_pos (by omega) (joint_hept_pos (Finset.mem_erase.mp hr).2)))
  have hj : Q q z≤∏ r∈z.primeFactors.erase q,Q q (z/r) := by
    apply Nat.le_of_dvd hk
    rw [reset_quotient ha]
    by_contra ho
    obtain ⟨r,y,hr,hn,hy,hb⟩ := factor_missing h.pair.right (by omega : 0<z) ho
    have hf := Finset.mem_erase.mpr ⟨hn,Nat.mem_primeFactors.mpr
      ⟨prime_iff.mp hr,⟨y,hy⟩,by omega⟩⟩
    have hd := Finset.dvd_prod_of_mem (fun r=>Q q (z/r)) hf
    rw [show z/r=y by rw [hy,Nat.mul_div_cancel_left _ (by have := hr.large;omega)]] at hd
    exact hb (dvd_trans (residual_dvd ..) hd)
  rw [←quot,Nat.mul_assoc]
  apply le_trans (Nat.mul_le_mul hj (joint_mild_lower hc hm))
  rw [show z.primeFactors.erase q=z.primeFactors.filter (fun i=>i≠q) by ext;simp [and_comm],Finset.prod_filter,←Finset.prod_mul_distrib]
  apply le_of_eq
  apply Finset.prod_congr rfl
  intro i _
  unfold jointMildGapTerm
  split
  · next hn=>rw [if_neg (Ne.symm hn),quot]
  · next hn=>have hn' : i=q := by exact of_not_not hn
             rw [if_pos hn'.symm,Nat.one_mul]

theorem joint_mild_gap_term (hr : r∈z.primeFactors) (hq : q≤r) :
    jointMildGapTerm q z r≤a (z-1) := by
  obtain ⟨hp,dr,_⟩ := Nat.mem_primeFactors.mp hr
  have h₂ := joint_hept_pos hr
  have h₃ := Nat.mul_div_cancel' dr
  unfold jointMildGapTerm
  split
  · exact term_mono (by have := Nat.mul_lt_mul_of_pos_right hp.one_lt h₂;omega)
  exact term_mono (by have := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hq (by omega)) h₂;omega)

theorem joint_mild_gap_top (hp : p∈z.primeFactors)
    (hi : p≤r) (hq : 0<q) :
    jointMildGapTerm q z r≤a (q*(z/p)) := by
  have hp' := Nat.pos_of_dvd_of_pos (joint_orbit_factor hp).dvd
    (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2)
  have h₀ : z/r≤z/p := Nat.div_le_div_left hi hp'
  unfold jointMildGapTerm
  split
  · exact term_mono (le_trans h₀ (Nat.le_mul_of_pos_left _ hq))
  exact term_mono (Nat.mul_le_mul_left q h₀)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_mild_gap_prod
#print axioms A211384Rounding.joint_mild_gap_term
#print axioms A211384Rounding.joint_mild_gap_top
