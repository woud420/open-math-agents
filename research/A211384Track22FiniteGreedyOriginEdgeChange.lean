import A211384Track22FiniteGreedyOriginEdgeFactor

/-!
# Both divisibility bounds for previous assignments across one prime layer
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat} {D : Nat→Nat}

theorem OriginStrip.edge_past (h : OriginStrip D b) (hp : IsPrime p) (hq : 0<q)
    (hz : 0<z) (hl : l⊆originCaps p z) (hi : i∈l) (hu : u∈originTill q l i) :
    originPast D q l i u∣originPast D (p*q) l i u ∧
    originPast D (p*q) l i u∣
      originEdgePart D (p*q*z) (q*z) u * originPast D q l i u := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have ht := Nat.mul_pos hp' hq
  have hn := Nat.mul_pos ht hz
  have hv : ∀ j∈l,0<j := fun _ hj=>((origin_caps_iff hz).mp (hl hj)).1.1.1
  have hd : ∀ j∈l,p*q*j∣p*q*z :=
    fun _ hj=>Nat.mul_dvd_mul_left _ ((origin_caps_iff hz).mp (hl hj)).1.1.2.2
  have hu' := (origin_edge_iff hp hq hz hl hi).mp hu
  have hh := (origin_till_iff ht hv hi).mp hu'.1
  have hx := (h.past_spec ht hv hi (u:=u)).mp (Nat.dvd_refl _)
  constructor
  · apply (h.past_spec hq hv hi).mpr
    refine ⟨Nat.dvd_trans ?_ hx.1,fun v hw ht=>hx.2 v (origin_edge_sub hp hq hz hl hi hw) ht⟩
    apply Finset.lcm_mono_fun
    intro j hj
    apply origin_branch_divides (Nat.mul_pos ht (hv j (Finset.mem_erase.mp hj).2))
    rw [Nat.mul_assoc]
    exact Nat.dvd_mul_left ..
  have hy := fun {v : Nat}=>origin_edge_extend (v:=v) (c:=originPast D q l i u) D hn (Nat.mul_pos hq hz) (Nat.dvd_trans hh.1 (hd i hi)) hu'.2
  apply (h.past_spec ht hv hi).mpr
  constructor
  · apply Finset.lcm_dvd
    intro j hj
    obtain ⟨he,hj⟩ := Finset.mem_erase.mp hj
    apply hy (hd j hj) (hh.2 j hj he)
    intro w hw hm
    have hm' := origin_edge_old hp hz (hl hj) hw hm
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_trans (origin_branch_divides
      (Nat.mul_pos hq (hv j hj)) hm' D) (Finset.dvd_lcm
        (f:=originBranchLeaf D q) (Finset.mem_erase.mpr ⟨he,hj⟩))) _
  intro v hw he
  have hc := ((origin_till_iff ht hv hi).mp hw).1
  have hc' := Nat.pos_of_dvd_of_pos hc (Nat.mul_pos ht (hv i hi))
  apply hy (Nat.dvd_trans hc (hd i hi)) (fun hh=>Nat.not_le_of_gt he (Nat.le_of_dvd hc' hh))
  intro w hw' hm
  exact h.past_old hq hv hi (origin_edge_old hp hz (hl hi) (Nat.dvd_trans hw' hc) hm)
    (lt_of_le_of_lt (Nat.le_of_dvd hc' hw') he)

end A211384Rounding
#print axioms A211384Rounding.OriginStrip.edge_past
