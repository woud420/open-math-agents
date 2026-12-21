import A211384Track22FiniteGreedyOriginTollQuad

/-!
# A weighted private deficit must be paid on the same deletion by a multiplier ratio or collisions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def originTillCost (p z : Nat) (l : Finset Nat) (i : Nat) :=
  originTillBill (p*p*z) (p*p) l i * originTillBill (p*p*z) 1 l i

theorem OriginTillSet.ratio (h : OriginTillSet p p z d k l) (hp : 0<p)
    (hz : 0<z) (hi : i∈l) :
    originWeight z d k i*(originTillMass (p*p) l i * originTillMass 1 l i) <
      originTillCost p z l i*(originTillMass p l i*originTillMass p l i) := by
  have ht := Nat.mul_pos hp hp
  have hn := Nat.mul_pos ht hz
  have hl : ∀ j∈l,0<j := fun _ hj=>((prime_rows_iff hz).mp (h.1 hj)).1.1
  have hu : ∀ j∈l,j∣z := fun _ hj=>((prime_rows_iff hz).mp (h.1 hj)).1.2.2
  have h₀ : 0<1 := by decide
  have hv := origin_leaf_exact_pos hp hl
  have hw := h.2.2.row hi h.2.1 hv hv (origin_leaf_exact_pos ht hl) (origin_leaf_exact_pos h₀ hl)
  have hd := Nat.le_of_dvd (origin_till_mass_pos hp hl hi) (origin_till_mass hp hl hi)
  have hb : 0<originTillCost p z l i := Nat.mul_pos
    (origin_till_bill_pos hn _ _ _) (origin_till_bill_pos hn _ _ _)
  have he : originTillMass (p*p) l i * originTillMass 1 l i ∣
      originTillCost p z l i *
      (originDelta (originLeaf (p*p)) l i * originDelta (originLeaf 1) l i) := by
    unfold originTillCost
    rw [Nat.mul_mul_mul_comm]
    exact Nat.mul_dvd_mul
      (origin_till_cost hn ht hl (fun _ hj=>Nat.mul_dvd_mul_left _ (hu _ hj)) hi)
      (origin_till_cost hn h₀ hl (fun _ hj=>by
        rw [Nat.one_mul];exact Nat.dvd_mul_left_of_dvd (hu _ hj) _) hi)
  have hf : ∀ q,0<q → 0<originDelta (originLeaf q) l i :=
    fun _ hq=>Nat.pos_of_dvd_of_pos (residual_dvd ..) (positive (Nat.mul_pos hq (hl _ hi)))
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_dvd
    (Nat.mul_pos hb (Nat.mul_pos (hf _ ht) (hf _ h₀))) he))
  rw [Nat.mul_left_comm]
  exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hw (Nat.mul_le_mul hd hd)) hb

end A211384Rounding
#print axioms A211384Rounding.OriginTillSet.ratio
