import A211384Track22FiniteOrbitForkDistance

/-!
# Counting both kinds of rows at once
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_fork_rate (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (ht : 0<t) (hl : t*orbitCodeLoss z b*a (z-1)<a (z-1)^(i-2))
    (hc : (A211384Rounding.residual (Q q z) t).primeFactors.card≤2)
    (hd : d∣z) (hg : 300*i*d≤q) (hy : 1<z/d) :
    1+(if multiplier (q*(z/d))≤b then 1 else 0)≤(orbitForkSet q z b d).card := by
  have hz' := Nat.zero_lt_of_lt h.base
  have hd' := Nat.pos_of_dvd_of_pos hd hz'
  split
  · rename_i hm
    obtain ⟨_,_,hr⟩ := h.orbit_fork_force hz hs hf hh hi hp hq hw ht hl hc hd'
      (Nat.mul_div_cancel' hd).symm hg hy hm
    exact hr.two h.base hd
  rename_i hm
  have h₀ := Nat.le_mul_of_pos_right 300 hi
  have h₁ := Nat.mul_le_mul_right d h₀
  have h₂ := Nat.mul_le_mul_right (z/d) (show d≤q by omega)
  rw [Nat.mul_div_cancel' hd] at h₂
  exact Finset.card_pos.mpr ⟨z/d,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd,hz'.ne'⟩,by omega,by omega⟩,dvd_refl _⟩⟩

def OrbitForkRange (q z i : Nat) (S : Finset Nat) :=
  ∀ d∈S,d∣z ∧ 300*i*d≤q ∧ 1<z/d

theorem Peak.orbit_fork_total (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (ht : 0<t) (hl : t*orbitCodeLoss z b*a (z-1)<a (z-1)^(i-2))
    (hc : (A211384Rounding.residual (Q q z) t).primeFactors.card≤2)
    {S : Finset Nat} (ha : OrbitForkRange q z i S)
    (hg : ∀ d∈S,∀ j∈S,d<j → q*z<Nat.lcm d j*(z-1)) :
    S.card+(S.filter fun d=>multiplier (q*(z/d))≤b).card≤(orbitForkPool q z b).card := by
  have hs' : (↑S : Set Nat).PairwiseDisjoint (orbitForkSet q z b) := by
    intro d hd j hj hn
    rcases lt_or_gt_of_ne hn with ht'|ht'
    · exact orbit_fork_disjoint h.base (ha d hd).1 (ha j hj).1 (hg d hd j hj ht')
    exact (orbit_fork_disjoint h.base (ha j hj).1 (ha d hd).1 (hg j hj d hd ht')).symm
  have h₀ := Finset.card_le_card (show S.biUnion (orbitForkSet q z b)⊆orbitForkPool q z b from
    Finset.biUnion_subset.mpr (fun _ _=>Finset.filter_subset _ _))
  rw [Finset.card_biUnion hs'] at h₀
  refine le_trans ?_ h₀
  have h₁ := Finset.sum_le_sum (s:=S) fun d hd=>h.orbit_fork_rate hz hs hf hh hi hp hq hw
    ht hl hc (ha d hd).1 (ha d hd).2.1 (ha d hd).2.2
  simpa only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_one,
    Finset.card_filter] using h₁

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_fork_rate
#print axioms A211384Rounding.Peak.orbit_fork_total
