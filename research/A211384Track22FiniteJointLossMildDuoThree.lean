import A211384Track22FiniteJointLossMildDuoExclude

/-!
# Three large primes at every offset and five total when divisible by three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_duo_three (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) (hq : 41≤q)
    (he : a (q*(z/5))≤1458*a d) (ht : d<q*(z/5))
    (hl : 5*((q*(z/5))/5)<d) (hu : q*(z/5)≤d+3) (ha : a d=modulus d)
    (hq' : q≤43) : 3≤(jointMarginSet d).card := by
  by_cases hn : 6∣d
  · have hv := h.joint_margin_six hz hs hf hh hd ho hc h₅ hq he ht hl hu ha hn hq'
    obtain ⟨x,rfl⟩ := hn
    by_contra! h₀
    exact h.joint_duo_exclude hz hs hf hh hd ho hc h₅ hq hq' he ht hl hu ha (by omega)
  exact h.joint_margin_skip hz hs hf hh hd ho hc h₅ hq he ht hl hu ha hn

theorem Peak.joint_duo_five (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) (hq : 41≤q)
    (he : a (q*(z/5))≤1458*a d) (ht : d<q*(z/5))
    (hl : 5*((q*(z/5))/5)<d) (hu : q*(z/5)≤d+3) (ha : a d=modulus d)
    (hq' : q≤43) (hp : 3∣d) : 5≤d.primeFactors.card := by
  have hd' : d≠0 := (Nat.zero_lt_of_lt hl).ne'
  have hsub : jointMarginSet d⊆d.primeFactors := Finset.filter_subset _ _
  have hi {p : Nat} (hp : Nat.Prime p) (hpd : p∣d) (hp' : p≤3) :
      insert p (jointMarginSet d)⊆d.primeFactors ∧ p∉jointMarginSet d := by
    have hm := Nat.mem_primeFactors.mpr ⟨hp,hpd,hd'⟩
    exact ⟨Finset.insert_subset hm hsub,fun h=> Nat.not_lt_of_ge hp' (joint_margin_mem h).2.2⟩
  obtain ⟨hh₃,h₃⟩ := hi (by decide : Nat.Prime 3) hp (by decide)
  by_cases hn : 2∣d
  · obtain ⟨hh₂,h₂⟩ := hi (by decide : Nat.Prime 2) hn (by decide)
    have hc' := Finset.card_le_card (Finset.insert_subset
      (hh₂ (Finset.mem_insert_self 2 _)) hh₃)
    rw [Finset.card_insert_of_notMem (by simp [h₂]),Finset.card_insert_of_notMem h₃] at hc'
    have hv := h.joint_duo_three hz hs hf hh hd ho hc h₅ hq he ht hl hu ha hq'
    omega
  have hv := h.joint_margin_odd hz hs hf hh hd ho hc h₅ hq he ht hl hu ha hn hq'
  have hc' := Finset.card_le_card hh₃
  rw [Finset.card_insert_of_notMem h₃] at hc'
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_duo_three
#print axioms A211384Rounding.Peak.joint_duo_five
