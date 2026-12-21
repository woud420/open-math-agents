import A211384Track22FiniteGreedyOriginEdgeTotal

/-!
# Private deficits reduce to an earlier denominator and a single upper-layer intersection
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def originVoucher (p : Nat) (l : Finset Nat) (i : Nat) :=
  residual (originDelta (originLeaf p) l i ^ 2)
    (originDelta (originLeaf (p*p)) l i * originDelta (originLeaf 1) l i)

def originOffset (p : Nat) (l : Finset Nat) (i : Nat) :=
  residual (originBack (p*p) l i) (originBack p l i)

def originIntersection (p : Nat) (l : Finset Nat) (i : Nat) :=
  Nat.gcd (originDelta (originLeaf p) l i) (originOffset p l i)

theorem origin_back_pos (hq : 0<q) (hv : ∀ j∈l,0<j) (i : Nat) : 0<originBack q l i :=
  origin_leaf_exact_pos hq (fun _ hj=>hv _ (Finset.mem_erase.mp hj).2)

theorem origin_increment_pos (hq : 0<q) (hi : 0< i) (l : Finset Nat) :
    0<originDelta (originLeaf q) l i :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (positive (Nat.mul_pos hq hi))

theorem origin_voucher_pos (hp : 0<p) (hi : 0< i) (l : Finset Nat) :
    0<originVoucher p l i :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.pow_pos (origin_increment_pos hp hi l))

theorem origin_offset_pos (hp : 0<p) (hv : ∀ j∈l,0<j) (i : Nat) :
    0<originOffset p l i :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (origin_back_pos (Nat.mul_pos hp hp) hv i)

theorem origin_intersection_pos (hp : 0<p) (hi : 0< i) (l : Finset Nat) :
    0<originIntersection p l i :=
  Nat.gcd_pos_of_pos_left _ (origin_increment_pos hp hi l)

theorem origin_loss_value (hp : 0<p) (hi : 0< i) (t : Nat) :
    (lossDiv p p i).factorization t =
      (a (p*i)).factorization t + (a (p*i)).factorization t -
        ((a (p*p*i)).factorization t + (a i).factorization t) := by
  have hv := Nat.mul_pos hp hi
  rw [lossDiv,joint_value_residual (q_pos hp hi) (q_pos hp hv)]
  have h₁ := origin_value_mul (q_pos hp hi) (positive hi) t
  have h₂ := origin_value_mul (q_pos hp hv) (positive hv) t
  rw [quot] at h₁
  rw [quot,←Nat.mul_assoc] at h₂
  omega

theorem origin_increment_value (hq : 0<q) (hv : ∀ j∈l,0<j) (hi : i∈l) (t : Nat) :
    (originDelta (originLeaf q) l i).factorization t =
      (a (q*i)).factorization t-(originBack q l i).factorization t :=
  joint_value_residual (positive (Nat.mul_pos hq (hv _ hi))) (origin_back_pos hq hv i) t

end A211384Rounding
#print axioms A211384Rounding.origin_loss_value
#print axioms A211384Rounding.origin_increment_value
