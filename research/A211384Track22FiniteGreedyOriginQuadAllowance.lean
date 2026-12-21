import A211384Track22FiniteGreedyOriginQuad

/-!
# The scaling error at every singleton is covered by one common allowance
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originQuadD (b x : Nat) := Nat.lcmUpto b^(x.log2+1)
def originQuadCost (b p q z : Nat) :=
  originQuadD b (p*z)*originQuadD b (q*z)*(originQuadD b (p*q*z)*originQuadD b z)

theorem origin_quad_damped (hu : 0<u) (hi : 0< i) (hl : u*i≤x) (b : Nat) :
    originLeaf u i∣originLeafD u b i*originQuadD b x := by
  have hx := Nat.mul_pos hu hi
  have hv : originScaled 1 1 (Nat.lcmUpto b) (u*i)∣originLeafD u b i :=
    Finset.dvd_lcm (f:=originScaled 1 1 (Nat.lcmUpto b)) (Nat.mem_divisors_self _ hx.ne')
  rw [originScaled,origin_leaf_free] at hv
  apply Nat.dvd_trans ((residual_spec (positive hx)).mp hv)
  apply Nat.mul_dvd_mul (Nat.dvd_refl _)
  apply pow_dvd_pow
  rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
  exact Nat.add_le_add_right (Nat.log_mono_right hl) _

theorem origin_quad_total (hu : 0<u) (hz : 0<z) (b : Nat) :
    (primeRows z).lcm (originLeaf u)∣(primeRows z).lcm (originLeafD u b)*originQuadD b (u*z) := by
  apply Finset.lcm_dvd
  intro i hi
  have hv := ((prime_rows_iff hz).mp hi).1
  exact Nat.dvd_trans (origin_quad_damped hu hv.1 (Nat.mul_le_mul_left _ hv.2.1.le) b)
    (Nat.mul_dvd_mul_right (Finset.dvd_lcm hi) _)

theorem origin_quad_lower (hu : 0<u) (hi : CornerIndex z i) (b : Nat) :
    a (u*i)≤originLeafD u b i*originQuadD b (u*z) := by
  exact Nat.le_of_dvd (Nat.mul_pos (origin_damped_pos (by decide : 0<1) (Nat.mul_pos hu hi.1))
    (Nat.pow_pos (Nat.lcmUpto_pos _))) (origin_quad_damped hu hi.1 (Nat.mul_le_mul_left _ hi.2.1.le) b)

theorem Peak.origin_quad_cell (h : Peak p q z) (hn : ¬Nat.Prime z)
    (hi : i∈primeRows z) (b : Nat) :
    originLeafD p b i*originLeafD q b i ≤
      (originQuadD b (p*q*z)*originQuadD b z)*(originLeafD (p*q) b i*originLeafD 1 b i) := by
  have hz := Nat.zero_lt_of_lt h.base
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hv := (prime_rows_iff hz).mp hi
  have hx := rise_cut_large h.base (fun h=>hn (prime_iff.mp h)) hv
  have hu := h.before p q i h.pair hx (Nat.mul_lt_mul_of_pos_left hv.1.2.1 (Nat.mul_pos hp hq))
  have hh := Nat.mul_le_mul_right (a i*a (q*i)) hu
  rw [←Nat.mul_assoc,quot,Nat.mul_left_comm _ (a i),quot,←Nat.mul_assoc p] at hh
  have hw := Nat.mul_le_mul (origin_quad_lower (Nat.mul_pos hp hq) hv.1 b)
    (origin_quad_lower (by decide : 0<1) hv.1 b)
  rw [Nat.one_mul,Nat.one_mul,Nat.mul_comm _ (a i)] at hw
  apply le_trans (Nat.mul_le_mul (Nat.le_of_dvd (positive (Nat.mul_pos hp hv.1.1))
      (origin_leaf_dvd hp hv.1.1)) (Nat.le_of_dvd (positive (Nat.mul_pos hq hv.1.1))
      (origin_leaf_dvd hq hv.1.1)))
  apply le_trans hh
  convert hw using 1 <;> ac_rfl

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_quad_cell
#print axioms A211384Rounding.origin_quad_total
