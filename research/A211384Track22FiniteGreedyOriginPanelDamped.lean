import A211384Track22FiniteGreedyOriginPanelCost

/-!
# A global allowance for all earlier terms on the shifted side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat} {B : Nat}

def originLeafD (q b i : Nat) := originDamped 1 1 (Nat.lcmUpto b) (q*i)

theorem origin_leaf_free (i : Nat) : cofaceFree 1 1 i=a i := by
  rw [cofaceFree,Nat.one_mul,show a 1=1 by decide]
  simp [residual]

theorem origin_leaf_dvd (hq : 0<q) (hi : 0< i) : originLeafD q b i∣originLeaf q i := by
  rw [originLeaf,←origin_leaf_free]
  exact origin_damped_dvd (by decide) (Nat.mul_pos hq hi)

theorem origin_leaf_positive (hq : 0<q) (hz : 0<z) (hl : l⊆primeRows z) (b : Nat) :
    0<l.lcm (originLeafD q b) := by
  apply Nat.pos_of_ne_zero
  rw [Finset.lcm_ne_zero_iff]
  exact fun _ hi=>(origin_damped_pos (by decide : 0<1)
    (Nat.mul_pos hq ((prime_rows_iff hz).mp (hl hi)).1.1)).ne'

theorem origin_leaf_bound (hq : 0<q) (hz : 0<z) (b : Nat) :
    (primeRows z).lcm (originLeaf q)∣(primeRows z).lcm (originLeafD q b)*originGlobal 1 q z b := by
  apply Finset.lcm_dvd
  intro i hi
  have hv := ((prime_rows_iff hz).mp hi).1
  have hx := Nat.mul_pos hq hv.1
  have hu : originScaled 1 1 (Nat.lcmUpto b) (q*i)∣originLeafD q b i :=
    Finset.dvd_lcm (f:=originScaled 1 1 (Nat.lcmUpto b)) (Nat.mem_divisors_self _ hx.ne')
  rw [originScaled,origin_leaf_free] at hu
  apply Nat.dvd_trans ((residual_spec (positive hx)).mp hu)
  apply Nat.mul_dvd_mul (Finset.dvd_lcm hi)
  apply pow_dvd_pow
  exact le_trans (Nat.add_le_add_right (tie_log_drop hx
    (Nat.mul_lt_mul_of_pos_left hv.2.1 hq) (Nat.mul_dvd_mul_left q hv.2.2)).le _)
    (Nat.le_succ _)

theorem origin_leaf_step (hu : 0<u) (hb : 0<B)
    (hh : ∀ j, 0<j → j<u → j∣u → (originScaled 1 1 B j).factorization t≤k)
    (he : k<(originScaled 1 1 B u).factorization t) :
    B.factorization t<(multiplier u).factorization t := by
  have hv : (modulus u).factorization t ≤ k+u.log2*B.factorization t := by
    apply origin_modulus_bound hu
    intro j hj hl hd
    have hw := hh j hj hl hd
    rw [originScaled,origin_leaf_free,joint_value_residual (positive hj) (Nat.pow_pos hb),
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hw
    have : (j.log2+1)*B.factorization t≤u.log2*B.factorization t :=
      Nat.mul_le_mul_right (B.factorization t) (tie_log_drop hj hl hd)
    omega
  rw [originScaled,origin_leaf_free,joint_value_residual (positive hu) (Nat.pow_pos hb),
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,←multiplier_eq hu,
    origin_value_mul (mul_pos_of_step hu) (modulus_pos _),Nat.add_mul,Nat.one_mul] at he
  omega

end A211384Rounding
#print axioms A211384Rounding.origin_leaf_bound
#print axioms A211384Rounding.origin_leaf_step
