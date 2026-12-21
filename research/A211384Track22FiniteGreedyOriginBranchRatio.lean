import A211384Track22FiniteGreedyOriginBranchChoose

/-!
# Any private deficit still requires contributions among the retained multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat} {D : Nat→Nat}

def originBranchCost (D : Nat→Nat) (p z : Nat) (l : Finset Nat) (i : Nat) :=
  originBranchBill D (p*p*z) (p*p) l i * originBranchBill D (p*p*z) 1 l i

theorem OriginBranchSet.ratio (h : OriginBranchSet D b p p z d k l) (hh : OriginStrip D b) (hp : 0<p)
    (hz : 0<z) (hi : i∈l) :
    originWeight z d k i*(originBranchMass D (p*p) l i * originBranchMass D 1 l i) <
      originBranchCost D p z l i*(originBranchMass D p l i*originBranchMass D p l i) := by
  have ht := Nat.mul_pos hp hp
  have hn := Nat.mul_pos ht hz
  have hl : ∀ j∈l,0<j := fun _ hj=>((prime_rows_iff hz).mp (h.1 hj)).1.1
  have hu : ∀ j∈l,j∣z := fun _ hj=>((prime_rows_iff hz).mp (h.1 hj)).1.2.2
  have h₀ : 0<1 := by decide
  have hv := hh.leaves_pos hp hl
  have hw := h.2.2.row hi h.2.1 hv hv (hh.leaves_pos ht hl) (hh.leaves_pos h₀ hl)
  have hd := Nat.le_of_dvd (hh.branch_mass_pos hp hl hi) (hh.branch_mass hp hl hi)
  have hb : 0<originBranchCost D p z l i := Nat.mul_pos
    (hh.branch_bill_pos hn _ _ _) (hh.branch_bill_pos hn _ _ _)
  have he : originBranchMass D (p*p) l i * originBranchMass D 1 l i ∣
      originBranchCost D p z l i *
      (originDelta (originBranchLeaf D (p*p)) l i * originDelta (originBranchLeaf D 1) l i) := by
    unfold originBranchCost
    rw [Nat.mul_mul_mul_comm]
    exact Nat.mul_dvd_mul
      (hh.branch_cost hn ht hl (fun _ hj=>Nat.mul_dvd_mul_left _ (hu _ hj)) hi)
      (hh.branch_cost hn h₀ hl (fun _ hj=>by
        rw [Nat.one_mul];exact Nat.dvd_mul_left_of_dvd (hu _ hj) _) hi)
  have hf : ∀ q,0<q → 0<originDelta (originBranchLeaf D q) l i :=
    fun _ hq=>Nat.pos_of_dvd_of_pos (residual_dvd ..) (hh.term (Nat.mul_pos hq (hl _ hi)))
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_dvd
    (Nat.mul_pos hb (Nat.mul_pos (hf _ ht) (hf _ h₀))) he))
  rw [Nat.mul_left_comm]
  exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hw (Nat.mul_le_mul hd hd)) hb

end A211384Rounding
#print axioms A211384Rounding.OriginBranchSet.ratio
