import A211384Track22FiniteGreedyOriginEdge

/-!
# Previous private assignments can be written using a single lcm denominator
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat} {D : Nat→Nat}

def originPast (D : Nat→Nat) (q : Nat) (l : Finset Nat) (i u : Nat) :=
  originPriorLcm (originTill q l i) (originBranchAfter D (originBranchBack D q l i)) u *
    originBranchBack D q l i

theorem OriginStrip.past_spec (h : OriginStrip D b) (hq : 0<q) (hv : ∀ j∈l,0<j) (hi : i∈l) :
    originPast D q l i u∣x ↔
      originBranchBack D q l i∣x ∧
      ∀ v∈originTill q l i,v<u → originBranch D v∣x := by
  constructor
  · intro he
    refine ⟨Nat.dvd_trans (Nat.dvd_mul_left ..) he,?_⟩
    intro v hw ht
    have hh := Nat.pos_of_dvd_of_pos ((origin_till_iff hq hv hi).mp hw).1 (Nat.mul_pos hq (hv i hi))
    apply Nat.dvd_trans _ he
    exact (residual_spec (h.term hh)).mp (Finset.dvd_lcm
      (f:=originBranchAfter D (originBranchBack D q l i)) (Finset.mem_filter.mpr ⟨hw,ht⟩))
  rintro ⟨⟨c,hc⟩,hh⟩
  rw [hc,Nat.mul_comm _ c]
  apply Nat.mul_dvd_mul_right
  apply Finset.lcm_dvd
  intro v hm
  obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hm
  have hw := Nat.pos_of_dvd_of_pos ((origin_till_iff hq hv hi).mp hm).1 (Nat.mul_pos hq (hv i hi))
  rw [originBranchAfter,residual_spec (h.term hw),Nat.mul_comm,←hc]
  exact hh v hm hl

theorem OriginStrip.past_old (h : OriginStrip D b) (hq : 0<q) (hv : ∀ j∈l,0<j) (hi : i∈l)
    (hd : v∣q*i) (ht : v<u) : originBranch D v∣originPast D q l i u := by
  by_cases he : v∈originTill q l i
  · exact ((h.past_spec hq hv hi).mp (Nat.dvd_refl _)).2 _ he ht
  exact Nat.dvd_mul_left_of_dvd (origin_branch_miss D hq hv hi hd he) _

theorem OriginStrip.past_share (h : OriginStrip D b) (hu : 0<u) :
    originBranchShare D q l i u = residual (originBranch D u) (originPast D q l i u) := by
  rw [originPast,Nat.mul_comm,residual_cancel (h.term hu)]
  rfl

theorem OriginStrip.past_supplier (h : OriginStrip D b) (hq : 0<q) (hv : ∀ j∈l,0<j)
    (hi : i∈l) (hu : u∈originTill q l i) : originBranchShare D q l i u∣D u := by
  have hd := ((origin_till_iff hq hv hi).mp hu).1
  apply h.branch_bound (Nat.pos_of_dvd_of_pos hd (Nat.mul_pos hq (hv i hi)))
  intro v _ _ he
  by_cases hx : v∈originTill q l i
  · exact Or.inl hx
  exact Or.inr (origin_branch_miss D hq hv hi (Nat.dvd_trans he hd) hx)

end A211384Rounding
#print axioms A211384Rounding.OriginStrip.past_spec
#print axioms A211384Rounding.OriginStrip.past_share
