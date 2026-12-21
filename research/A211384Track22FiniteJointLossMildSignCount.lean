import A211384Track22FiniteJointLossMildSignUnique
import A211384Track22FiniteJointLossMildMarginOdd

/-!
# Three distinct prime factors at every late jump, and four below 47
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_sign_latest (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) (hq : 41≤q)
    (he : a (q*(z/5))≤1458*a d) (ht : d<q*(z/5))
    (hl : 5*((q*(z/5))/5)<d) (hu : q*(z/5)≤d+3) (ha : a d=modulus d) (hq' : q≤43) :
    4≤d.primeFactors.card := by
  rcases h.joint_margin_six_minimum hz hs hf hh hd ho hc h₅ hq hq' he ht hl hu ha with hv|⟨_,h₂,h₃⟩
  · exact hv
  exact le_trans (by decide : 4≤6) (le_trans
    (h.joint_margin_empty hz hs hf hh hd ho hc h₅ hq he ht hl hu ha h₂ h₃)
    (Finset.card_le_card (Finset.filter_subset _ _)))

theorem Peak.joint_sign_final (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) (hq : 41≤q)
    (he : a (q*(z/5))≤1458*a d) (ht : d<q*(z/5))
    (hl : 5*((q*(z/5))/5)<d) (hu : q*(z/5)≤d+3) (ha : a d=modulus d) :
    3≤d.primeFactors.card := by
  by_cases hn : 6∣d
  · have hm := h.joint_fold_support hz hs hf hh ho hc h₅
    obtain ⟨p,hp,hp'⟩ := joint_sign_small hm ht hu hl
    have hd' : d≠0 := (Nat.zero_lt_of_lt hl).ne'
    have hh : {2,3,p}⊆d.primeFactors := Finset.insert_subset
      (Nat.mem_primeFactors.mpr ⟨by decide,by omega,hd'⟩)
      (Finset.insert_subset (Nat.mem_primeFactors.mpr ⟨by decide,by omega,hd'⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hp).1))
    have hv := Finset.card_le_card hh
    exact le_trans (le_of_eq (by simp [show 3≠p by omega,show 2≠p by omega])) hv
  exact le_trans (h.joint_margin_skip hz hs hf hh hd ho hc h₅ hq he ht hl hu ha hn)
    (Finset.card_le_card (Finset.filter_subset _ _))

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_sign_latest
#print axioms A211384Rounding.Peak.joint_sign_final
