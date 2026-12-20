import A211384Track22FiniteFourthJoint
import A211384Track22FiniteCornerPrimeCut
import A211384Track22FiniteCornerNetJoint
import A211384Track22FiniteCornerEscape
import A211384Track22Dyadic

/-!
# Both tails beyond the square-root logarithm occupy at most half the room
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointLevel (p z : Nat) := 4*rootIndex p z+1

def jointFar (p z : Nat) :=
  ∏ r∈rungRest p z (jointLevel p z), Q p (z/r)

theorem joint_far_pos (hp : 0<p) : 0<jointFar p z :=
  Finset.prod_pos fun _ hr=>q_pos hp (tie_mass_div (Finset.mem_filter.mp hr).1).1

theorem joint_level_size (hp : 1<p) : z<(p^jointLevel p z+1)^(rootIndex p z+1) := by
  have h₁ := Nat.lt_succ_sqrt (Nat.log p z)
  apply Nat.lt_of_lt_of_le (Nat.lt_pow_succ_log_self hp z)
  apply le_trans _ (Nat.pow_le_pow_left (Nat.le_succ (p^jointLevel p z)) (rootIndex p z+1))
  rw [←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by omega)
  exact Nat.le_trans h₁ (Nat.mul_le_mul (by unfold jointLevel rootIndex;omega)
    (by unfold rootIndex;omega))

theorem joint_far_count (hp : 1<p) (hz : 0<z) :
    (rungRest p z (jointLevel p z)).card≤rootIndex p z := by
  let l := rungRest p z (jointLevel p z)
  have he : (p^jointLevel p z+1)^l.card≤z := by
    rw [←Finset.prod_const]
    apply Nat.le_trans (Finset.prod_le_prod' (s:=l) (g:=fun i=>i)
      (fun i hi=>(Finset.mem_filter.mp hi).2))
    exact Nat.le_of_dvd hz (Nat.dvd_trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
      (Nat.prod_primeFactors_dvd z))
  exact Nat.le_of_not_lt fun hh=>Nat.not_le_of_gt (joint_level_size hp)
    (le_trans (Nat.pow_le_pow_right (by omega) hh) he)

theorem Prior.joint_power (h : Prior n) (hp : IsPrime p)
    (hz : 27≤z) (hn : z≤n) (hs : SmallFour z)
    (hr₀ : r∈rungRest p z (k+1)) :
    Q p (z/r)^k≤a (z-1) := by
  obtain ⟨hr,ht⟩ := Finset.mem_filter.mp hr₀
  have hu := rung_delete_gt (by omega : 0<z) hs hr
  have hv := positive (by omega : 0<z/r)
  have h₁ := hp.large
  by_cases he : p=2
  · subst p
    have hh := Nat.mul_lt_mul_of_pos_right ht (by omega : 0<z/r)
    rw [Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hr).2.1] at hh
    have hg := h.repeat_odd hu (by decide : 0<1) (by decide)
      (m:=k) (v:=z-1) (by rw [Nat.pow_succ,Nat.mul_assoc] at hh;rw [show (1:Nat)+1=2 by decide];omega) (by omega)
    rw [Nat.one_mul] at hg
    exact le_trans (Nat.le_mul_of_pos_right _ hv) hg
  have hg := h.rung_repeat hp (by omega) hn hs hr (by decide : 0<1) (k:=k)
    (by rw [Nat.mul_one];exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) ht)
    (by omega)
  rw [Nat.one_mul] at hg
  exact le_trans (Nat.le_mul_of_pos_right _ hv) hg

theorem Prior.joint_far (h : Prior n) (hp : IsPrime p)
    (hz : 27≤z) (hn : z≤n) (hs : SmallFour z) :
    jointFar p z^4≤a (z-1) := by
  have hc := joint_far_count hp.large (by omega : 0<z)
  have hx : jointFar p z^(4*rootIndex p z)≤a (z-1)^rootIndex p z := by
    apply le_trans _ (Nat.pow_le_pow_right (positive (by omega)) hc)
    rw [jointFar,←Finset.prod_pow,←Finset.prod_const]
    exact Finset.prod_le_prod' fun _ hr=>h.joint_power hp hz hn hs hr
  rw [Nat.pow_mul] at hx
  exact Nat.le_of_not_lt fun hh=>Nat.not_le_of_gt (Nat.pow_lt_pow_left hh
    (by unfold rootIndex;omega : rootIndex p z≠0)) hx

end A211384Rounding
#print axioms A211384Rounding.joint_far_pos
#print axioms A211384Rounding.joint_level_size
#print axioms A211384Rounding.joint_far_count
#print axioms A211384Rounding.Prior.joint_power
#print axioms A211384Rounding.Prior.joint_far
