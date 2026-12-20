import A211384Track22FiniteGreedyOriginSquareChain

/-!
# Square recurrence charged to the common divisor of the earlier multiplier and strict quotient loss
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {f : Nat → Nat}

theorem origin_squared_price (hp : IsPrime p) (hz : 0<z) (ha : a (p*z)=modulus (p*z))
    (hh : ∀ j,CornerIndex z j → originLinear p z c j∣b*f j) :
    requirement p p z∣(b^(z.log2+1)*(∏ j∈z.properDivisors,f j))^2*c := by
  have hv := positive (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hz)
  rw [requirement]
  apply (residual_spec (Nat.mul_pos hv hv)).mpr
  rw [Nat.mul_assoc _ c,Nat.mul_comm c,←Nat.pow_two,ha]
  apply origin_mod_pow hp hz
    (Nat.dvd_mul_left_of_dvd (origin_squared_base hp.large hz (Nat.dvd_refl _) c) _)
  intro j hj hl hu
  apply Nat.dvd_trans (origin_squared_chain hp hz ⟨hj,hl,hu⟩
    (lt_trans hl Nat.lt_log2_self) hh)
  exact Nat.mul_dvd_mul_right (pow_dvd_pow_of_dvd (Nat.mul_dvd_mul_left _
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))) _) _

def originDiagonal (p z c b i : Nat) :=
  residual (Nat.gcd (residual (lossDiv p p i) c)
    (originLevelCost p z (originCancel p p z c) i)) b

def originDiagonalMass (p z c b s : Nat) :=
  ∏ i∈originShallow p p z c b s, originDiagonal p z c b i

theorem origin_diagonal_pos (hp : 0<p) (hi : 0< i) (z c b : Nat) :
    0<originDiagonal p z c b i :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.gcd_pos_of_pos_right _
    (origin_level_pos hp hi _ _))

theorem origin_diagonal_dvd (hp : 1<p) (hi : CornerIndex z i) (hd : c∣d) (b : Nat) :
    originLinear p z d i∣b*originDiagonal p z c b i := by
  have hh := origin_level_pos (Nat.zero_lt_of_lt hp) hi.1 z (originCancel p p z c)
  have hr := Nat.gcd_pos_of_pos_right (residual (lossDiv p p i) c) hh
  rw [Nat.mul_comm]
  exact Nat.dvd_trans (Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left ..)
    (origin_squared_old (Nat.zero_lt_of_lt hp) hi hd)) (origin_linear_level hp hi hd))
      ((residual_spec hr).mp (Nat.dvd_refl _))

end A211384Rounding
#print axioms A211384Rounding.origin_squared_price
#print axioms A211384Rounding.origin_diagonal_pos
#print axioms A211384Rounding.origin_diagonal_dvd
