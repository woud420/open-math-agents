import A211384Track22FiniteGreedyOriginCapChoose

/-!
# A single logarithmic allowance pays for four families and all prime-deletion weights
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_cap_budget {h g l u r : Nat} (hh : 72≤h) (hl : 3000000*h≤l)
    (hg : h*g≤30*l) (hr : r*100000≤l) (hu : u*(1000000*h)≤l) :
    (1+(r*g+((l+1)*u + 10*u*(16*l))))*(20*h+1)≤(l/6-24*h)*(l/6) := by
  have h₁ := Nat.mul_le_mul hr hg
  have h₂ := Nat.mul_le_mul_right l hu
  have h₃ := Nat.mul_le_mul_right l hl
  have h₄ := Nat.mul_le_mul_right (u*h) (show 1≤l by omega)
  have h₅ : l*l≤7*(l/6-24*h)*(7*(l/6)) := Nat.mul_le_mul (by omega) (by omega)
  have h₆ := Nat.le_mul_of_pos_left h (by omega : 0<l)
  rw [show r*100000*(h*g)=100000*(r*g*h) by ring,show l*(30*l)=30*(l*l) by ring] at h₁
  rw [show u*(1000000*h)*l=1000000*(l*(u*h)) by ring] at h₂
  rw [show 3000000*h*l=3000000*(l*h) by ring] at h₃
  rw [Nat.one_mul] at h₄
  rw [show 7*(l/6-24*h)*(7*(l/6))=49*((l/6-24*h)*(l/6)) by ring] at h₅
  apply le_trans (Nat.mul_le_mul_left _ (by omega : 20*h+1≤21*h))
  rw [show (1+(r*g+((l+1)*u+10*u*(16*l))))*(21*h) =
    21*h+21*(r*g*h)+21*(u*h)+3381*(l*(u*h)) by ring]
  omega

theorem origin_cap_fee (hz : 129≤z) (hp : p≤z) (hh : 72≤jointBits z) :
    (2*(originRate z^(primeRows z).card*z^originRateCut z*
      originBranchFee (Nat.lcmUpto (originRateCut z)) p p z))^originCapPower z ≤
        2^originCapLevel z := by
  have hz' : 1<z := by omega
  have hv := origin_cap_budget hh (origin_cap_depth hz' hh).1
    (origin_row_count hz' (by omega)) (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  have hx := (joint_bits_lower hz' (by omega)).2.2.1
  have ht : originBranchFee (Nat.lcmUpto (originRateCut z)) p p z=
      originQuadCost (originRateCut z) p p z := by
    unfold originBranchFee originBranchSpan originQuadCost originQuadD
    rw [Nat.one_mul]
  rw [ht]
  apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _))
      (le_trans (origin_quad_log hz hp hp _) (Nat.pow_le_pow_left (tie_lcm_limit (originRateCut z)) _)))) _)
  rw [originRate,←Nat.pow_mul 2 _,←Nat.pow_mul 2 _,←Nat.pow_mul 2 _,←Nat.pow_add,←Nat.pow_add,
    ←Nat.pow_succ',←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold originCapPower originRateCut originCapLevel originCapSide
  rw [Nat.succ_eq_add_one]
  convert hv using 1
  ring

end A211384Rounding
#print axioms A211384Rounding.origin_cap_fee
#print axioms A211384Rounding.origin_cap_budget
