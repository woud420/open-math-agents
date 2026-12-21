import A211384Track22FiniteGreedyOriginTollResult

/-!
# Comparisons after deleting a prescribed part of every greedy multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {D : Nat→Nat}

def originBranch (D : Nat→Nat) (i : Nat) : Nat :=
  D i*i.properDivisors.attach.lcm (fun u=>originBranch D u)
termination_by i
decreasing_by exact (Nat.mem_properDivisors.mp u.2).2

def originBranchMod (D : Nat→Nat) (i : Nat) :=
  i.properDivisors.lcm (originBranch D)

theorem origin_branch_mul (D : Nat→Nat) (i : Nat) :
    D i*originBranchMod D i=originBranch D i := by
  conv => rhs;rw [originBranch]
  congr 1
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro v hv
    exact Finset.dvd_lcm (f:=fun u=>originBranch D u.val)
      (Finset.mem_attach i.properDivisors ⟨v,hv⟩)
  apply Finset.lcm_dvd
  intro v _
  exact Finset.dvd_lcm v.2

theorem origin_branch_spec (hi : 0< i) :
    originBranchMod D i∣x ↔ ∀ u,0<u → u< i → u∣i → originBranch D u∣x := by
  constructor
  · exact fun h u _ hl hd=>Nat.dvd_trans
      (Finset.dvd_lcm (f:=originBranch D) (Nat.mem_properDivisors.mpr ⟨hd,hl⟩)) h
  intro h
  apply Finset.lcm_dvd
  intro u hu
  obtain ⟨hv,hl,hd⟩ := (corner_row_iff hi).mp hu
  exact h u hv hl hd

theorem origin_branch_divides (hi : 0< i) (hd : u∣i) (D : Nat→Nat) :
    originBranch D u∣originBranch D i := by
  by_cases he : u=i
  · rw [he]
  rw [←origin_branch_mul D i]
  exact Nat.dvd_mul_left_of_dvd ((origin_branch_spec hi).mp (Nat.dvd_refl _) _
    (Nat.pos_of_dvd_of_pos hd hi) (Nat.lt_of_le_of_ne (Nat.le_of_dvd hi hd) he) hd) _

def OriginStrip (D : Nat→Nat) (b : Nat) :=
  ∀ u,0<u → D u∣multiplier u ∧ multiplier u∣D u*b

theorem OriginStrip.pos (h : OriginStrip D b) (hi : 0< i) : 0<D i :=
  Nat.pos_of_dvd_of_pos (h i hi).1 (mul_pos_of_step hi)

end A211384Rounding
#print axioms A211384Rounding.origin_branch_spec
#print axioms A211384Rounding.origin_branch_mul
#print axioms A211384Rounding.origin_branch_divides
