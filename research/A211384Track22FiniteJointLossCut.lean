import A211384Track22FiniteJointLossCutEdge

/-!
# Disjoint sets of prime deletions supporting a large common divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {e : Finset Nat}

def jointCutSet (p q z : Nat) (e : Finset Nat) :=
  ((z.primeFactors.erase p ∩ e) ×ˢ (z.primeFactors.erase q \ e))

def jointCut (p q z d : Nat) (e : Finset Nat) :=
  (jointCutSet p q z e).lcm (fun v=>jointNet p q z d v.1 v.2)

theorem joint_cut_mem (h : (r,s)∈jointCutSet p q z e) :
    r∈z.primeFactors ∧ s∈z.primeFactors ∧ r≠p ∧ s≠q ∧ r∈e ∧ s∉e ∧ r≠s := by
  obtain ⟨hr,hs⟩ := Finset.mem_product.mp h
  obtain ⟨hr,he⟩ := Finset.mem_inter.mp hr
  obtain ⟨hs,hf⟩ := Finset.mem_sdiff.mp hs
  obtain ⟨ha,hb⟩ := Finset.mem_erase.mp hr
  obtain ⟨hc,hd⟩ := Finset.mem_erase.mp hs
  exact ⟨hb,hd,ha,hc,he,hf,fun hh=>hf (hh ▸ he)⟩

theorem joint_cut_dvd (hp : 0<p) (hq : 0<q) (hz : 0<z) :
    jointCut p q z d e ∣ residual (requirement p q z) d := by
  apply Finset.lcm_dvd
  rintro ⟨r,s⟩ hrs
  obtain ⟨hr,hs,_⟩ := joint_cut_mem hrs
  exact Nat.dvd_trans (joint_all_member hs) (joint_all_loss hp hq hz hr)

theorem joint_cut_pos (hp : 0<p) (hq : 0<q) (hz : 0<z) :
    0<jointCut p q z d e :=
  Nat.pos_of_dvd_of_pos (joint_cut_dvd hp hq hz)
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) (requirement_pos hp hq hz))

theorem joint_cut_item' (v : Nat × Nat) (h : v∈jointCutSet p q z e) :
    jointNet p q z d v.1 v.2∣jointCut p q z d e :=
  Finset.dvd_lcm (f:=fun v : Nat × Nat=>jointNet p q z d v.1 v.2) h

theorem joint_cut_item (hr : r∈z.primeFactors) (hs : s∈z.primeFactors)
    (hr' : r≠p) (hs' : s≠q) (he : r∈e) (he' : s∉e) :
    jointNet p q z d r s∣jointCut p q z d e := by
  have hh : (r,s)∈jointCutSet p q z e := Finset.mem_product.mpr
    ⟨Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hr',hr⟩,he⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hs',hs⟩,he'⟩⟩
  exact joint_cut_item' (r,s) hh

theorem Peak.joint_cut (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hv : riseZ p q z∣d) (hd : 0<d) :
    ∃ e⊆z.primeFactors,residual (requirement p q z) d≤jointCut p q z d e^4 := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz' := Nat.zero_lt_of_lt h.base
  refine joint_quarter_cut (l:=z.primeFactors) (f:=jointCut p q z d)
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) (requirement_pos hp hq hz'))
    (fun _ _=>joint_cut_pos hp hq hz') ?_
  intro t ht
  obtain ⟨r,hr,s,hs,hr',hs',hn,hw⟩ := h.joint_arrow_select hz hs hf hv hd ht
  exact ⟨r,hr,s,hs,hn,fun _ _ he he'=>Nat.dvd_trans hw (joint_cut_item hr hs hr' hs' he he')⟩

end A211384Rounding
#print axioms A211384Rounding.joint_cut_mem
#print axioms A211384Rounding.joint_cut_dvd
#print axioms A211384Rounding.joint_cut_pos
#print axioms A211384Rounding.Peak.joint_cut
