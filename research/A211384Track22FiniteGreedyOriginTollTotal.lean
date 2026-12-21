import A211384Track22FiniteGreedyOriginTollCurvature

/-!
# Each row uses disjoint endpoints and the entire family spends at most twice the common-factor product
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def originAllTolls (n : Nat) := ∏ u∈n.properDivisors,originTollStep n u

theorem origin_till_total_bill (hn : 0<n) (hq : 0<q) (hl : ∀ j∈l,0<j)
    (hd : ∀ j∈l,q*j∣n) (ht : ∀ j∈l,q*j<n) :
    (∏ i∈l,originTillBill n q l i) ∣ originAllTolls n := by
  have hm : (↑l : Set Nat).PairwiseDisjoint (originTill q l) := by
    intro i hi j hj he
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact ((origin_till_iff hq hl hi).mp hu).2 j hj he.symm
      ((origin_till_iff hq hl hj).mp hv).1
  unfold originAllTolls originTillBill
  rw [←Finset.prod_biUnion hm]
  apply Finset.prod_dvd_prod_of_subset
  intro u hu
  obtain ⟨i,hi,hv⟩ := Finset.mem_biUnion.mp hu
  have hx := ((origin_till_iff hq hl hi).mp hv).1
  exact (corner_row_iff hn).mpr ⟨Nat.pos_of_dvd_of_pos hx (Nat.mul_pos hq (hl i hi)),
    lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos hq (hl i hi)) hx) (ht i hi),Nat.dvd_trans hx (hd i hi)⟩

theorem origin_till_total_cost (hp : 0<p) (hz : 0<z) (hl : l⊆primeRows z) :
    (∏ i∈l,originTillCost p z l i) ∣ originAllTolls (p*p*z)^2 := by
  have ht := Nat.mul_pos hp hp
  have hn := Nat.mul_pos ht hz
  have hv : ∀ j∈l,CornerIndex z j := fun _ hj=>((prime_rows_iff hz).mp (hl hj)).1
  have hu : ∀ j∈l,0<j := fun _ hj=>(hv _ hj).1
  unfold originTillCost
  rw [Finset.prod_mul_distrib,pow_two]
  apply Nat.mul_dvd_mul
  · exact origin_till_total_bill hn ht hu (fun _ hj=>Nat.mul_dvd_mul_left _ (hv _ hj).2.2)
      (fun _ hj=>Nat.mul_lt_mul_of_pos_left (hv _ hj).2.1 ht)
  exact origin_till_total_bill hn (by decide) hu
    (fun _ hj=>by rw [Nat.one_mul];exact Nat.dvd_mul_left_of_dvd (hv _ hj).2.2 _)
    (fun _ hj=>by rw [Nat.one_mul];exact lt_of_lt_of_le (hv _ hj).2.1 (Nat.le_mul_of_pos_left _ ht))

theorem origin_all_toll_pos (hn : 0<n) : 0<originAllTolls n :=
  Finset.prod_pos (fun _ _=>origin_toll_pos hn _)

theorem origin_till_exclusive (hz : 0<z) (hl : l⊆primeRows z) (hi : i∈l) (hj : j∈l)
    (hne : i≠j) (hu : u∈originTipping p l i) (hv : v∈originTipping p l j) : ¬u∣v := by
  have ht : ∀ j∈l,0<j := fun _ hj=>((prime_rows_iff hz).mp (hl hj)).1.1
  have hh := ((origin_till_one ht hi).mp (Finset.mem_filter.mp hu).1).2 j hj hne.symm
  exact fun h=>hh (Nat.dvd_trans h ((origin_till_one ht hj).mp (Finset.mem_filter.mp hv).1).1)

end A211384Rounding
#print axioms A211384Rounding.origin_till_total_cost
#print axioms A211384Rounding.origin_till_exclusive
