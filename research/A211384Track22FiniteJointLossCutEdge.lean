import A211384Track22FiniteJointLossCutAverage

/-!
# Finding an edge for each surviving prime power after subtracting diagonal losses
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_arrow_top (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (ht : IsPrime t) (hn : 0<(requirement p q z).factorization t) :
    ∃ r∈z.primeFactors, ∃ s∈z.primeFactors, r≠p ∧ s≠q ∧
      t^((requirement p q z).factorization t)∣jointCell p q z r s := by
  have hp := h.pair.left
  have hq := h.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' := Nat.zero_lt_of_lt h.base
  let n := (requirement p q z).factorization t
  obtain ⟨f,g,ha⟩ := h.joint_grid_walk hz hs hf ht hn
  have hi := (ha.2.2.2.1.1 n hn (le_refl _)).1
  have hj := (ha.2.2.2.2.1 n hn (le_refl _)).1
  obtain ⟨r,hr⟩ := joint_complement_exists hi
  obtain ⟨s,hs⟩ := joint_complement_exists hj
  obtain ⟨hr',hrd,_⟩ := Nat.mem_primeFactors.mp hr
  obtain ⟨hs',hsd,_⟩ := Nat.mem_primeFactors.mp hs
  have hrs := Nat.dvd_trans hrd hi.complement.2.1
  have hss := Nat.dvd_trans hsd hj.complement.2.1
  have hr₀ := Nat.mem_primeFactors.mpr ⟨hr',hrs,hz'.ne'⟩
  have hs₀ := Nat.mem_primeFactors.mpr ⟨hs',hss,hz'.ne'⟩
  obtain ⟨h₂,_,_,h₃,h₄⟩ := ha.cell hp hq (Nat.le_refl n) (Nat.le_refl n) (by omega)
  rw [show n+n-n=n by omega] at h₂
  have hi' : f n∣z/r := (Nat.dvd_div_iff_mul_dvd hrs).mpr (Nat.dvd_trans
    (Nat.mul_dvd_mul_right hrd (f n)) (by rw [hi.complement.2.2]))
  have hj' : g n∣z/s := (Nat.dvd_div_iff_mul_dvd hss).mpr (Nat.dvd_trans
    (Nat.mul_dvd_mul_right hsd (g n)) (by rw [hj.complement.2.2]))
  refine ⟨r,hr₀,s,hs₀,fun he=>h₃ (he ▸ hrd),fun he=>h₄ (he ▸ hsd),Nat.dvd_trans h₂ ?_⟩
  exact corner_restrict
    (Nat.mul_pos (positive (Nat.mul_pos hp' hi.1)) (positive (Nat.mul_pos hq' hj.1)))
    (Nat.mul_pos (positive (Nat.mul_pos hp' (joint_index hr₀).1))
      (positive (Nat.mul_pos hq' (joint_index hs₀).1)))
    (Nat.mul_dvd_mul (divides (Nat.mul_dvd_mul_left p hi'))
      (divides (Nat.mul_dvd_mul_left q hj'))) (Nat.dvd_refl _)

theorem Peak.joint_arrow_select (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hv : riseZ p q z∣d) (hd : 0<d)
    (ht : t∈(residual (requirement p q z) d).primeFactors) :
    ∃ r∈z.primeFactors, ∃ s∈z.primeFactors, r≠p ∧ s≠q ∧ r≠s ∧
      t^((residual (requirement p q z) d).factorization t)∣jointNet p q z d r s := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hx := requirement_pos hp hq (Nat.zero_lt_of_lt h.base)
  obtain ⟨ht,hu,hb⟩ := Nat.mem_primeFactors.mp ht
  have ha := ht.factorization_pos_of_dvd hb hu
  have hn := ht.factorization_pos_of_dvd hx.ne'
    (Nat.dvd_trans hu (residual_dvd ..))
  obtain ⟨r,hr,s,hs,hr',hs',hw⟩ := h.joint_arrow_top hz hs hf (prime_iff.mpr ht) hn
  have hi := joint_cell_pos hp hq hr hs
  have hj : 0<jointNet p q z d r s := Nat.pos_of_dvd_of_pos (residual_dvd ..) hi
  have hc : t^((residual (requirement p q z) d).factorization t)∣jointNet p q z d r s := by
    rw [ht.pow_dvd_iff_le_factorization hj.ne',jointNet,joint_value_residual hx hd,
      joint_value_residual hi hd]
    exact Nat.sub_le_sub_right ((ht.pow_dvd_iff_le_factorization hi.ne').mp hw) _
  refine ⟨r,hr,s,hs,hr',hs',?_,hc⟩
  rintro rfl
  have h' : jointNet p q z d r r=1 := joint_arrow_loop hp hq (joint_index hr) hv
  rw [h'] at hc
  exact Nat.ne_of_gt (Nat.one_lt_pow ha.ne' ht.one_lt) (Nat.eq_one_of_dvd_one hc)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_arrow_top
#print axioms A211384Rounding.Peak.joint_arrow_select
