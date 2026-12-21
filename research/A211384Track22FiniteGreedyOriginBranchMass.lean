import A211384Track22FiniteGreedyOriginBranchCharge

/-!
# Private valuation levels in an arbitrary retained sequence
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat} {D : Nat→Nat}

def originBranchLeaf (D : Nat→Nat) (q i : Nat) := originBranch D (q*i)
def originBranchBack (D : Nat→Nat) (q : Nat) (l : Finset Nat) (i : Nat) :=
  (l.erase i).lcm (originBranchLeaf D q)

theorem origin_branch_miss (D : Nat→Nat) (hq : 0<q) (hl : ∀ j∈l,0<j) (hi : i∈l)
    (hd : u∣q*i) (hn : u∉originTill q l i) : originBranch D u∣originBranchBack D q l i := by
  rw [origin_till_iff hq hl hi] at hn
  push Not at hn
  obtain ⟨j,hj,he,hu⟩ := hn hd
  exact Nat.dvd_trans (origin_branch_divides (Nat.mul_pos hq (hl j hj)) hu D) (Finset.dvd_lcm
    (f:=originBranchLeaf D q) (Finset.mem_erase.mpr ⟨he,hj⟩))

def originBranchShare (D : Nat→Nat) (q : Nat) (l : Finset Nat) (i : Nat) :=
  originAssign (originTill q l i) (originBranchAfter D (originBranchBack D q l i))

theorem OriginStrip.branch_total (h : OriginStrip D b) (hq : 0<q) (hl : ∀ j∈l,0<j) (hi : i∈l) :
    (∏ u∈originTill q l i,originBranchShare D q l i u)=originDelta (originBranchLeaf D q) l i := by
  have hx := Nat.mul_pos hq (hl i hi)
  have hu : ∀ u∈originTill q l i,0<u :=
    fun _ hv=>Nat.pos_of_dvd_of_pos ((origin_till_iff hq hl hi).mp hv).1 hx
  rw [originBranchShare,origin_assign_all (D:=originBranchAfter D (originBranchBack D q l i)) (fun _ hv=>Nat.pos_of_dvd_of_pos
    (residual_dvd ..) (h.term (hu _ hv)))]
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro u hv
    exact corner_restrict (h.term (hu _ hv)) (h.term hx)
      (origin_branch_divides hx ((origin_till_iff hq hl hi).mp hv).1 D) (Nat.dvd_refl _)
  by_cases he : q*i∈originTill q l i
  · exact Finset.dvd_lcm he
  have hm := origin_branch_miss D hq hl hi (Nat.dvd_refl _) he
  exact Nat.dvd_trans ((residual_spec (h.term hx)).mpr (by rw [Nat.one_mul];exact hm)) (one_dvd _)

def originBranchMass (D : Nat→Nat) (q : Nat) (l : Finset Nat) (i : Nat) :=
  ∏ u∈originTill q l i,D u

def originBranchBill (D : Nat→Nat) (n q : Nat) (l : Finset Nat) (i : Nat) :=
  ∏ u∈originTill q l i,originBranchCharge D n u

theorem OriginStrip.branch_mass (h : OriginStrip D b) (hq : 0<q) (hl : ∀ j∈l,0<j) (hi : i∈l) :
    originDelta (originBranchLeaf D q) l i∣originBranchMass D q l i := by
  rw [←h.branch_total hq hl hi]
  apply Finset.prod_dvd_prod_of_dvd
  intro u hu
  have hd := ((origin_till_iff hq hl hi).mp hu).1
  apply h.branch_bound (Nat.pos_of_dvd_of_pos hd (Nat.mul_pos hq (hl i hi)))
  intro v _ _ hv
  by_cases he : v∈originTill q l i
  · exact Or.inl he
  exact Or.inr (origin_branch_miss D hq hl hi (Nat.dvd_trans hv hd) he)

theorem OriginStrip.branch_cost (h : OriginStrip D b) (hn : 0<n) (hq : 0<q) (hl : ∀ j∈l,0<j)
    (hd : ∀ j∈l,q*j∣n) (hi : i∈l) :
    originBranchMass D q l i ∣ originBranchBill D n q l i * originDelta (originBranchLeaf D q) l i := by
  rw [←h.branch_total hq hl hi,originBranchBill,←Finset.prod_mul_distrib]
  apply Finset.prod_dvd_prod_of_dvd
  intro u hu
  have hv := (origin_till_iff hq hl hi).mp hu
  have hu' := Nat.pos_of_dvd_of_pos hv.1 (Nat.mul_pos hq (hl i hi))
  have hd' := Nat.dvd_trans hv.1 (hd i hi)
  apply h.branch_assign hn hu' hd'
  · exact fun _ he=>Nat.dvd_trans ((origin_till_iff hq hl hi).mp he).1 (hd i hi)
  apply Finset.lcm_dvd
  intro j hj
  obtain ⟨he,hj⟩ := Finset.mem_erase.mp hj
  exact origin_branch_single D hn hu' hd' (hd j hj) (hv.2 j hj he)

theorem OriginStrip.branch_mass_pos (h : OriginStrip D b) (hq : 0<q) (hl : ∀ j∈l,0<j) (hi : i∈l) :
    0<originBranchMass D q l i := by
  apply Finset.prod_pos
  exact fun _ hu=>h.pos (Nat.pos_of_dvd_of_pos
    ((origin_till_iff hq hl hi).mp hu).1 (Nat.mul_pos hq (hl i hi)))

theorem OriginStrip.branch_bill_pos (h : OriginStrip D b) (hn : 0<n) (q : Nat) (l : Finset Nat) (i : Nat) :
    0<originBranchBill D n q l i := Finset.prod_pos (fun _ _=>h.charge_pos hn _)

end A211384Rounding
#print axioms A211384Rounding.OriginStrip.branch_mass
#print axioms A211384Rounding.OriginStrip.branch_cost
