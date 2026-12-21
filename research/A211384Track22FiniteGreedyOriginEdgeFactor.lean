import A211384Track22FiniteGreedyOriginEdgePast

/-!
# An older assigned share can be reduced only by the new upper layer
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat} {D : Nat→Nat}

def originEdgeRows (n y u : Nat) :=
  (originPartners n u).filter (fun v=>¬u∣y ∨ ¬v∣y)

def originEdgePart (D : Nat→Nat) (n y u : Nat) :=
  ∏ v∈originEdgeRows n y u,D v

def originEdgeCharge (D : Nat→Nat) (n y u : Nat) :=
  ∏ v∈originEdgeRows n y u,Nat.gcd (D u) (D v)

theorem OriginStrip.edge_charge_pos (h : OriginStrip D b) (hn : 0<n) (y u : Nat) :
    0<originEdgeCharge D n y u := by
  apply Finset.prod_pos
  intro v hv
  exact Nat.gcd_pos_of_pos_right _ (h.pos
    ((corner_row_iff hn).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).1)

theorem origin_edge_extend (D : Nat→Nat) (hn : 0<n) (hy : 0<y) (hu : u∣n) (hu' : u∣y)
    (hv : v∣n) (he : ¬u∣v)
    (hw : ∀ w,w∣v → w∣y → originBranch D w∣c) :
    originBranch D v∣originEdgePart D n y u*c := by
  have hx := Nat.pos_of_dvd_of_pos hv hn
  have ht := origin_branch_interval D hx (Nat.gcd_dvd_left v y)
  have hf : v.divisors \ (Nat.gcd v y).divisors⊆originEdgeRows n y u := by
    intro w hh
    obtain ⟨hh,hg⟩ := Finset.mem_sdiff.mp hh
    have hd := (Nat.mem_divisors.mp hh).1
    have ht' := Nat.dvd_trans hd hv
    have hn' : ¬u∣w := fun h=>he (Nat.dvd_trans h hd)
    have hm : ¬w∣y := fun h=>hg (Nat.mem_divisors.mpr
      ⟨Nat.dvd_gcd hd h,(Nat.gcd_pos_of_pos_right _ hy).ne'⟩)
    have hl : w<n := Nat.lt_of_le_of_ne (Nat.le_of_dvd hn ht')
      (fun h=>hn' (by rwa [h]))
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr
      ⟨ht',hl⟩,hn',fun h=>hm (Nat.dvd_trans h hu')⟩,Or.inr hm⟩
  exact Nat.dvd_trans ht (Nat.mul_dvd_mul (Finset.prod_dvd_prod_of_subset _ _ _ hf)
    (hw _ (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)))

end A211384Rounding
#print axioms A211384Rounding.origin_edge_extend
#print axioms A211384Rounding.OriginStrip.edge_charge_pos
