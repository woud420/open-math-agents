import A211384Track22FiniteGreedyOriginJointSingle

/-!
# Every surviving joint contribution forces charges on all intermediate proper multiples
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginSideBill (p q z c b s i x : Nat) :=
  CornerIndex z i ∧ z/i<originRadius p s ∧ ¬p∣z/i ∧ x∣residual (multiplier (p*i)) b ∧
    ∀ r∈(z/i).primeFactors,x∣residual (spanRisePart p z r) (originCancel p q z c*b)

theorem origin_side_bill (hp : 1<p) (hq : 0<q) (hz : 0<z)
    (hi : i∈originShallow p q z c b s) (hj : CornerIndex z j) (hd : c∣d) :
    OriginSideBill p q z c b s i (originCell p q z d b (i,j)) := by
  have hp' := Nat.zero_lt_of_lt hp
  have hi' := origin_close_row hz hi
  have hv := origin_cell_side hp hq hz hi' hj hd b
  have he := origin_active_no_cover hp' hz (Finset.mem_filter.mp hi).2.1
  refine ⟨hi',?_,?_,Nat.dvd_trans hv (origin_extra_source hp' hi'.1 _ _ _).2,
    fun _ hr=>Nat.dvd_trans hv (origin_extra_charge hp' hi' hr _ _)⟩
  · apply Nat.lt_of_mul_lt_mul_right (a:=i)
    rw [hi'.complement.2.2]
    exact (Finset.mem_filter.mp hi).2.2
  intro hh
  apply he
  exact Nat.dvd_mul_right_of_dvd (divides (by
    simpa only [hi'.complement.2.2] using Nat.mul_dvd_mul_right hh i)) _

theorem origin_cell_old (hp : 0<p) (hq : 0<q)
    (hi : 0< i) (hj : 0<j) (hu : CornerIndex z u) (he : i∣u) (hf : j∣u)
    (hd : c∣d) (b : Nat) :
    originCell p q z d b (i,j)∣residual (lossDiv p q u) (c*b) := by
  have h₀ := corner_earlier hp hq hi hj hu.1 hu.2.1 hu.2.2 he hf
  have h₁ : 0<lossDiv p q u := loss_pos hp hu.1
  rw [residual_cancel h₁]
  apply corner_restrict (origin_joint_pos hp hq hi hj)
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) h₁) _ (Nat.dvd_refl b)
  exact Nat.dvd_trans (Nat.gcd_dvd_left ..)
    (corner_restrict (Nat.pos_of_dvd_of_pos h₀ h₁) h₁ h₀ hd)

theorem origin_cell_top (hp : 1<p) (hq : 0<q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j) (hd : c∣d) (b : Nat) :
    originCell p q z d b (i,j)∣residual (requirement p q z) (c*b) :=
  Nat.dvd_trans (origin_cell_side hp hq hz hi hj hd b) (origin_extra_required hp hq hi c b)

end A211384Rounding
#print axioms A211384Rounding.origin_side_bill
#print axioms A211384Rounding.origin_cell_old
#print axioms A211384Rounding.origin_cell_top
