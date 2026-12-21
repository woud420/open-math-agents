import A211384Track22FiniteGreedyOriginEdgeCharges

/-!
# Both bounds on the private increment across an arbitrary prime layer
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat} {D : Nat→Nat}

def originEdgeBill (D : Nat→Nat) (p q z : Nat) (l : Finset Nat) (i : Nat) :=
  ∏ u∈originTill (p*q) l i,originEdgeCharge D (p*q*z) (q*z) u

def originEdgeGain (D : Nat→Nat) (p q : Nat) (l : Finset Nat) (i : Nat) :=
  ∏ u∈originTill (p*q) l i \ originTill q l i,D u

theorem OriginStrip.edge_split (h : OriginStrip D b) (hp : IsPrime p) (hq : 0<q)
    (hz : 0<z) (hl : l⊆originCaps p z) (hi : i∈l) :
    (∏ u∈originTill (p*q) l i,originEdgeSaved D q l i u) =
      originEdgeGain D p q l i * originDelta (originBranchLeaf D q) l i := by
  have hv : ∀ j∈l,0<j := fun _ hj=>((origin_caps_iff hz).mp (hl hj)).1.1.1
  rw [←Finset.prod_sdiff (origin_edge_sub hp hq hz hl hi),←h.branch_total hq hv hi]
  congr 1
  · exact Finset.prod_congr rfl (fun _ hu=>if_neg (Finset.mem_sdiff.mp hu).2)
  exact Finset.prod_congr rfl (fun _ hu=>if_pos hu)

theorem OriginStrip.edge_shift (h : OriginStrip D b) (hp : IsPrime p) (hq : 0<q)
    (hz : 0<z) (hl : l⊆originCaps p z) (hi : i∈l) :
    originDelta (originBranchLeaf D (p*q)) l i ∣
      originEdgeGain D p q l i * originDelta (originBranchLeaf D q) l i ∧
    originEdgeGain D p q l i * originDelta (originBranchLeaf D q) l i ∣
      originEdgeBill D p q z l i * originDelta (originBranchLeaf D (p*q)) l i := by
  have hv : ∀ j∈l,0<j := fun _ hj=>((origin_caps_iff hz).mp (hl hj)).1.1.1
  rw [←h.edge_split hp hq hz hl hi,←h.branch_total (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hq) hv hi]
  constructor
  · exact Finset.prod_dvd_prod_of_dvd _ _ (fun _ hu=>(h.edge_saved hp hq hz hl hi hu).1)
  rw [originEdgeBill,←Finset.prod_mul_distrib]
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun _ hu=>(h.edge_saved hp hq hz hl hi hu).2)

theorem origin_edge_gain_low (hp : IsPrime p) (hv : ∀ j∈l,0<j) (hi : i∈l) :
    originEdgeGain D p 1 l i = ∏ u∈originTipping p l i,D (p*u) := by
  have hx : Function.Injective (fun u=>p*u) :=
    fun _ _ he=>Nat.mul_left_cancel (Nat.zero_lt_of_lt hp.large) he
  rw [originEdgeGain,Nat.mul_one]
  change (∏ u∈originUpperRim p l i,D u)=_
  rw [origin_till_tip hp hv hi,Finset.prod_image hx.injOn]

theorem origin_edge_gain_high (hp : IsPrime p) (hv : ∀ j∈l,0<j) (hi : i∈l) :
    originEdgeGain D p p l i = ∏ u∈originTipping p l i,D (p*(p*u)) := by
  have hx : Function.Injective (fun u=>p*u) :=
    fun _ _ he=>Nat.mul_left_cancel (Nat.zero_lt_of_lt hp.large) he
  rw [originEdgeGain,(origin_till_edge hp hv hi).1,Finset.prod_image hx.injOn,
    origin_till_tip hp hv hi,Finset.prod_image hx.injOn]

end A211384Rounding
#print axioms A211384Rounding.OriginStrip.edge_shift
#print axioms A211384Rounding.origin_edge_gain_high
