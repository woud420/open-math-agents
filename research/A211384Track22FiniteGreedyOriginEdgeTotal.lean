import A211384Track22FiniteGreedyOriginEdgeFall

/-!
# The row charges draw disjointly from a single restricted collision product
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat} {D : Nat→Nat}

def originEdgeTotal (D : Nat→Nat) (p z : Nat) :=
  ∏ u∈(p*p*z).properDivisors,originEdgeCharge D (p*p*z) (p*z) u

theorem OriginStrip.edge_total_pos (h : OriginStrip D b) (hp : 0<p) (hz : 0<z) :
    0<originEdgeTotal D p z :=
  Finset.prod_pos (fun _ _=>h.edge_charge_pos (Nat.mul_pos (Nat.mul_pos hp hp) hz) _ _)

theorem origin_edge_total (D : Nat→Nat) (hp : 0<p) (hz : 0<z) (hl : l⊆primeRows z) :
    (∏ i∈l,originEdgeBill D p p z l i) ∣ originEdgeTotal D p z := by
  have ht := Nat.mul_pos hp hp
  have hv : ∀ j∈l,0<j := fun _ hj=>((prime_rows_iff hz).mp (hl hj)).1.1
  have hm : (↑l : Set Nat).PairwiseDisjoint (originTill (p*p) l) :=
    fun _ hi _ hj he=>origin_edge_disjoint ht hv hi hj he
  unfold originEdgeTotal originEdgeBill
  rw [←Finset.prod_biUnion hm]
  apply Finset.prod_dvd_prod_of_subset
  intro u hu
  obtain ⟨i,hi,hw⟩ := Finset.mem_biUnion.mp hu
  have hx := ((origin_till_iff ht hv hi).mp hw).1
  have hy := ((prime_rows_iff hz).mp (hl hi)).1
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_trans hx (Nat.mul_dvd_mul_left _ hy.2.2),
    lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos ht hy.1) hx) (Nat.mul_lt_mul_of_pos_left hy.2.1 ht)⟩

def OriginEdgeTrace (D : Nat→Nat) (p z : Nat) (l : Finset Nat) :=
  l⊆originCaps p z ∧ 2≤l.card ∧
    ((∏ i∈l,originEdgeBill D p p z l i) ∣ originEdgeTotal D p z) ∧
    (∀ i∈l,originWeight z (originRate z) (originRateCut z) i *
      (∏ u∈originTipping p l i,D (p*(p*u))) <
      originEdgeBill D p p z l i * (∏ u∈originTipping p l i,D (p*u))) ∧
    (∀ i∈l,∀ j∈l,i≠j → ∀ u∈originTipping p l i,∀ v∈originTipping p l j,¬u∣v)

theorem Peak.origin_edge_trace (h : Peak p p z) (hz : 129≤z) (hn : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (hu : 72≤jointBits z) (hp : p≤z)
    (hd : OriginStrip D (Nat.lcmUpto (originRateCut z))) :
    ∃ l,OriginEdgeTrace D p z l := by
  have hz' := Nat.zero_lt_of_lt h.base
  obtain ⟨l,hl,ht⟩ := h.origin_cap_peak hz hn hs hf hh hu hp hd
  exact ⟨l,hl,ht.2.1,origin_edge_total D (Nat.zero_lt_of_lt h.pair.left.large) hz' ht.1,
    fun _ hi=>ht.edge_fall hd h.pair.left hz' hl hi,
    fun _ hi _ hj hn _ hu _ hv=>origin_till_exclusive hz' ht.1 hi hj hn hu hv⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_edge_trace
#print axioms A211384Rounding.origin_edge_total
