import A211384Track22FiniteGreedyOriginRectifyCell

/-!
# The reduced family still pays the slot price after a single allowance
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem origin_rect_pos (hp : 0<p) (hq : IsPrime q) (hz : 0<z)
    (hl : l⊆primeRows z) (b : Nat) :
    0<l.lcm (originBaseD p z b) ∧ 0<l.lcm (originReduced p q z b) := by
  constructor
  · apply Nat.pos_of_ne_zero
    rw [Finset.lcm_ne_zero_iff]
    exact fun _ hi=>(origin_base_pos hp ((prime_rows_iff hz).mp (hl hi)).1.1 z b).ne'
  apply Nat.pos_of_ne_zero
  rw [Finset.lcm_ne_zero_iff]
  intro i hi
  have hv := (prime_rows_iff hz).mp (hl hi)
  exact (origin_reduced_pos hp hq hv.1 hv.2 b).ne'

theorem origin_rect_old (hp : IsPrime p) (hz : 1<z)
    (ha : a z=modulus z) (hb : a (p*z)=modulus (p*z)) (b : Nat) :
    Q p z≤(primeRows z).lcm (originBaseD p z b)*originQuadD b (p*z) := by
  have hz' := Nat.zero_lt_of_lt hz
  have hp' := Nat.zero_lt_of_lt hp.large
  have hh := origin_quad_old hp hz ha hb b
  have hv : (primeRows z).lcm (originLeafD p b)∣(primeRows z).lcm (originBaseD p z b)*a z := by
    apply Finset.lcm_dvd
    intro i hi
    have hx := ((prime_rows_iff hz').mp hi).1.1
    apply Nat.dvd_trans ((residual_spec (origin_leaf_point hp' hx b)).mp
      (Finset.dvd_lcm (f:=originBaseD p z b) hi))
    apply Nat.mul_dvd_mul_left
    rw [←origin_leaf_free]
    exact origin_damped_dvd (by decide) hz'
  apply Nat.le_of_mul_le_mul_right _ (positive hz')
  rw [quot,Nat.mul_right_comm]
  exact le_trans hh (Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.mul_pos
    (origin_rect_pos hp' hp hz' (Finset.Subset.refl _) b).1 (positive hz')) hv))

theorem origin_rect_cover (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (ha : a z=modulus z) (hb : a (p*z)=modulus (p*z)) (hc : a (q*z)=modulus (q*z)) (b : Nat) :
    slots p q z * (primeRows z).lcm (originReduced p q z b) <
      ((primeRows z).lcm (originBaseD p z b)*(primeRows z).lcm (originLeafD q b))*
        (originQuadD b (p*z)*originQuadD b (q*z)) := by
  have hz' := Nat.zero_lt_of_lt hz
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hu := Nat.mul_lt_mul_of_pos_right (coface_price hq.large hp.large hz').1
    (positive (Nat.mul_pos hq' hz'))
  rw [slots_swap,Nat.mul_assoc] at hu
  have hv : (primeRows z).lcm (originReduced p q z b)∣(primeRows z).lcm (originLeafD (p*q) b) := by
    apply Finset.lcm_mono_fun
    intro i hi
    have hx := (prime_rows_iff hz').mp hi
    exact origin_reduced_dvd hp' hq hx.1 hx.2 _
  have ht := Nat.le_of_dvd (origin_leaf_positive (Nat.mul_pos hp' hq') hz' (Finset.Subset.refl _) _) hv
  apply lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_left _
    (le_trans ht (origin_quad_top hp hq hz ha hb hc b))) hu)
  rw [Nat.mul_mul_mul_comm _ _ (originQuadD b (p*z))]
  exact Nat.mul_le_mul (origin_rect_old hp hz ha hb b) (origin_quad_old hq hz ha hc b)

end A211384Rounding
#print axioms A211384Rounding.origin_rect_cover
