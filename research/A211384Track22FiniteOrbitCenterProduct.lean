import A211384Track22FiniteOrbitCenterLoss
import A211384Track22OrbitCenterStep

/-!
# Combining arbitrary odd deletions at one common index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem Prior.orbit_center_product (h : Prior n) (hp : 1<p) (hz : 0<z)
    (hl : ∀ r∈l, ¬2∣r ∧ r∣z)
    (hn : (∏ r∈l,r)*(p*z)<n) :
    (∏ r∈l,Q r (p*(z/r)))≤Q (∏ r∈l,r) (p*z) := by
  induction l using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.prod_empty]
    exact q_pos (by decide) (Nat.mul_pos (by omega) hz)
  | @insert r l hr ih =>
    have hi : ∀ r∈l, ¬2∣r ∧ r∣z := fun r hr=>hl r (Finset.mem_insert_of_mem hr)
    obtain ⟨ho,hd⟩ := hl r (Finset.mem_insert_self ..)
    have he := Nat.pos_of_dvd_of_pos hd hz
    have hv := Nat.div_pos (Nat.le_of_dvd hz hd) he
    have hc : 0<∏ r∈l,r := Finset.prod_pos fun r hr=>Nat.pos_of_dvd_of_pos (hi r hr).2 hz
    rw [Finset.prod_insert hr,Nat.mul_assoc r] at hn
    have hu := ih hi (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ he) hn)
    rw [Finset.prod_insert hr,Finset.prod_insert hr]
    apply le_trans (Nat.mul_le_mul_left _ hu)
    have hh := h.orbit_center_step ho (lt_of_le_of_lt (show 1≤z/r from hv) (lt_index hp hv)) hc
      (by rw [Nat.mul_left_comm r p,Nat.mul_div_cancel' hd]; exact hn)
    rwa [Nat.mul_left_comm r p,Nat.mul_div_cancel' hd] at hh

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_center_product
