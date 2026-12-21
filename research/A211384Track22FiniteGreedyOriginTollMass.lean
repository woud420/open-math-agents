import A211384Track22FiniteGreedyOriginTollBlock

/-!
# The gap between private multipliers and private lcm levels is local to the deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def originTillMass (q : Nat) (l : Finset Nat) (i : Nat) :=
  ∏ u∈originTill q l i,multiplier u

def originTillBill (n q : Nat) (l : Finset Nat) (i : Nat) :=
  ∏ u∈originTill q l i,originTollStep n u

theorem origin_till_mass (hq : 0<q) (hl : ∀ j∈l,0<j) (hi : i∈l) :
    originDelta (originLeaf q) l i∣originTillMass q l i := by
  rw [←origin_till_total hq hl hi]
  apply Finset.prod_dvd_prod_of_dvd
  intro u hu
  have hd := ((origin_till_iff hq hl hi).mp hu).1
  apply origin_toll_bound (Nat.pos_of_dvd_of_pos hd (Nat.mul_pos hq (hl i hi)))
  intro v _ _ hv
  by_cases he : v∈originTill q l i
  · exact Or.inl he
  exact Or.inr (origin_till_miss hq hl hi (Nat.dvd_trans hv hd) he)

theorem origin_till_cost (hn : 0<n) (hq : 0<q) (hl : ∀ j∈l,0<j)
    (hd : ∀ j∈l,q*j∣n) (hi : i∈l) :
    originTillMass q l i ∣ originTillBill n q l i * originDelta (originLeaf q) l i := by
  rw [←origin_till_total hq hl hi,originTillBill,←Finset.prod_mul_distrib]
  apply Finset.prod_dvd_prod_of_dvd
  intro u hu
  have hv := (origin_till_iff hq hl hi).mp hu
  have hu' := Nat.pos_of_dvd_of_pos hv.1 (Nat.mul_pos hq (hl i hi))
  have hd' := Nat.dvd_trans hv.1 (hd i hi)
  apply origin_toll_assign hn hu' hd'
  · exact fun _ he=>Nat.dvd_trans ((origin_till_iff hq hl hi).mp he).1 (hd i hi)
  apply Finset.lcm_dvd
  intro j hj
  obtain ⟨he,hj⟩ := Finset.mem_erase.mp hj
  exact origin_toll_single hn hu' hd' (hd j hj) (hv.2 j hj he)

theorem origin_till_mass_pos (hq : 0<q) (hl : ∀ j∈l,0<j) (hi : i∈l) :
    0<originTillMass q l i := by
  apply Finset.prod_pos
  exact fun _ hu=>mul_pos_of_step (Nat.pos_of_dvd_of_pos
    ((origin_till_iff hq hl hi).mp hu).1 (Nat.mul_pos hq (hl i hi)))

theorem origin_till_bill_pos (hn : 0<n) (q : Nat) (l : Finset Nat) (i : Nat) :
    0<originTillBill n q l i := Finset.prod_pos (fun _ _=>origin_toll_pos hn _)

end A211384Rounding
#print axioms A211384Rounding.origin_till_cost
#print axioms A211384Rounding.origin_till_mass
