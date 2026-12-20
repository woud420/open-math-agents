import A211384Track22FiniteJointLossPrice

/-!
# Every complementary deletion carries a large residual, including after the chosen tax
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointSpot (p q z c u v r : Nat) :=
  z<jointAll p q z c r^v ∧ r^u<jointAll p q z c r ∧
  jointAll p q z c r∣residual (spanRisePart p z r) c ∧
  jointAll p q z c r∣residual (requirement p q z) c

theorem joint_spot (hp : 0<p) (hq : 0<q) (hz : 0<z) (hr : r∈z.primeFactors)
    (ht : ¬jointAll p q z c r∣jointBadCost p q z c u v) :
    JointSpot p q z c u v r := by
  have hh : ¬(jointAll p q z c r≤r^u ∨ jointAll p q z c r^v≤z) := by
    intro hh
    exact ht (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hr,hh⟩))
  exact ⟨by omega,by omega,joint_all_span hp hq hr,joint_all_loss hp hq hz hr⟩

def JointMarked (p q z c u v t i j : Nat) :=
  ∀ r∈(z/i).primeFactors, ∀ s∈(z/j).primeFactors,
    JointSpot p q z c u v r ∧ JointSpot q p z c u v s ∧
    r*s<jointNet p q z c r s^v ∧ t∣jointNet p q z c r s ∧
    t∣residual (spanRisePart p z r) (Q p (q*(z/s))*c) ∧
    t∣residual (spanRisePart q z s) (Q q (p*(z/r))*c)

theorem joint_marked (hp : 0<p) (hq : 0<q)
    (hi : CornerIndex z i) (hj : CornerIndex z j)
    (hw : 1<t) (he : t∣residual (cornerRaw p q z i j) (jointTax p q z c u v)) :
    JointMarked p q z c u v t i j := by
  intro r hr s hs
  have ht := (joint_cover hi hr).1
  have hu := (joint_cover hj hs).1
  have hz := Nat.zero_lt_of_lt hi.2.1
  have hx := joint_cell_pos hp hq ht hu
  have hd := joint_cover_cell hp hq hi hj hr hs
  have hh := Nat.dvd_trans he (corner_restrict (Nat.pos_of_dvd_of_pos hd hx) hx hd (Nat.dvd_refl _))
  rw [jointTax,residual_cancel hx] at hh
  have hv : t∣jointNet p q z c r s := Nat.dvd_trans hh (residual_dvd ..)
  have hn : ¬jointNet p q z c r s∣
      (jointBadCost p q z c u v*jointBadCost q p z c u v)*jointLowCost p q z v c := by
    intro hn
    exact (Nat.ne_of_gt hw) (Nat.eq_one_of_dvd_one (Nat.dvd_trans hh
      ((residual_spec (Nat.pos_of_dvd_of_pos (residual_dvd ..) hx)).mpr
        (by rw [Nat.one_mul];exact hn))))
  have hd₁ := joint_cell_dvd hp hq ht hu
  have hd₂ := joint_cell_dvd hq hp hu ht
  have hh₁ : 0<spanRisePart p z r := Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (positive (Nat.mul_pos hp (tie_mass_div ht).1))
  have hh₂ : 0<spanRisePart q z s := Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (positive (Nat.mul_pos hq (tie_mass_div hu).1))
  refine ⟨joint_spot hp hq hz ht ?_,joint_spot hq hp hz hu ?_,?_,hv,?_,?_⟩
  · intro h
    exact hn (Nat.dvd_mul_right_of_dvd
      (Nat.dvd_mul_right_of_dvd (Nat.dvd_trans (joint_all_member hu) h) _) _)
  · intro h
    rw [joint_net_swap] at hn
    exact hn (Nat.dvd_mul_right_of_dvd
      (Nat.dvd_mul_left_of_dvd (Nat.dvd_trans (joint_all_member ht) h) _) _)
  · by_contra! h
    apply hn
    apply Nat.dvd_mul_left_of_dvd
    let f := fun r=>jointLow (jointNet p q z c r) (r*·) v
    exact Nat.dvd_trans (joint_low_dvd (g:=(r*·)) h)
      (Nat.dvd_trans (Finset.dvd_prod_of_mem (f r) hu)
        (Finset.dvd_prod_of_mem (fun r=>∏ s∈z.primeFactors,f r s) ht))
  · rw [residual_cancel hh₁]
    exact Nat.dvd_trans hv (corner_restrict hx (Nat.pos_of_dvd_of_pos (residual_dvd ..) hh₁) hd₁ (Nat.dvd_refl _))
  rw [residual_cancel hh₂]
  rw [joint_net_swap] at hv
  exact Nat.dvd_trans hv (corner_restrict (joint_cell_pos hq hp hu ht)
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) hh₂) hd₂ (Nat.dvd_refl _))

end A211384Rounding
#print axioms A211384Rounding.joint_spot
#print axioms A211384Rounding.joint_marked
