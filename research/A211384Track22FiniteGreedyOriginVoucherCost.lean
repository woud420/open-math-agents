import A211384Track22FiniteGreedyOriginVoucherAcross

/-!
# Only multiplier pairs straddling the selected row can contribute
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def originAcrossCost (p : Nat) (l : Finset Nat) (i : Nat) :=
  ∏ u∈originTill p l i, ∏ v∈originAcross p l i,Nat.gcd (multiplier u) (multiplier v)

theorem origin_offset_cost (hp : 0<p) (hv : ∀ j∈l,0<j) (i : Nat) :
    originOffset p l i∣∏ v∈originAcross p l i,multiplier v := by
  rw [originOffset,residual_spec (origin_back_pos (Nat.mul_pos hp hp) hv i)]
  apply Finset.lcm_dvd
  intro j hj
  have hh := hv j (Finset.mem_erase.mp hj).2
  have ht := Nat.mul_pos (Nat.mul_pos hp hp) hh
  have hd : p*j∣p*p*j := by rw [Nat.mul_assoc];exact Nat.dvd_mul_left ..
  apply Nat.dvd_trans ((residual_spec (positive ht)).mp (origin_mult_interval ht hd))
  exact Nat.mul_dvd_mul (Finset.prod_dvd_prod_of_subset _ _ _
    (fun _ hu=>Finset.mem_biUnion.mpr ⟨j,hj,hu⟩)) (Finset.dvd_lcm (f:=originLeaf p) hj)

theorem origin_across_cost (hp : 0<p) (hv : ∀ j∈l,0<j) (hi : i∈l) :
    originIntersection p l i∣originAcrossCost p l i := by
  have ht := Nat.dvd_trans (Nat.gcd_dvd_left (originDelta (originLeaf p) l i) (originOffset p l i))
    (origin_till_mass hp hv hi)
  have hh := Nat.dvd_trans (Nat.gcd_dvd_right (originDelta (originLeaf p) l i) (originOffset p l i))
    (origin_offset_cost hp hv i)
  apply Nat.dvd_trans (Nat.dvd_gcd hh ht)
  apply Nat.dvd_trans (origin_gcd_prod _ _ _)
  apply Finset.prod_dvd_prod_of_dvd
  intro u _
  rw [Nat.gcd_comm]
  exact origin_gcd_prod _ _ _

theorem origin_voucher_coprime (hp : 0<p) (hv : ∀ j∈l,0<j) (hi : i∈l) (hj : j∈l)
    (he : i≠j) : Nat.Coprime (originVoucher p l i) (originVoucher p l j) := by
  have hi' := positive (Nat.mul_pos hp (hv _ hi))
  have hj' := positive (Nat.mul_pos hp (hv _ hj))
  have h₁ : originDelta (originLeaf p) l i∣residual (a (p*i)) (a (p*j)) :=
    corner_restrict hi' hi' (Nat.dvd_refl _) (Finset.dvd_lcm
      (f:=originLeaf p) (Finset.mem_erase.mpr ⟨he.symm,hj⟩))
  have h₂ : originDelta (originLeaf p) l j∣residual (a (p*j)) (a (p*i)) :=
    corner_restrict hj' hj' (Nat.dvd_refl _) (Finset.dvd_lcm
      (f:=originLeaf p) (Finset.mem_erase.mpr ⟨he,hi⟩))
  have hh : Nat.Coprime (residual (a (p*i)) (a (p*j))) (residual (a (p*j)) (a (p*i))) := by
    unfold residual
    rw [Nat.gcd_comm (a (p*j))]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hi')
  have h₃ := (hh.of_dvd_left h₁).of_dvd_right h₂
  exact (((h₃.pow_left 2).pow_right 2).of_dvd_left (residual_dvd ..)).of_dvd_right (residual_dvd ..)

end A211384Rounding
#print axioms A211384Rounding.origin_across_cost
#print axioms A211384Rounding.origin_voucher_coprime
