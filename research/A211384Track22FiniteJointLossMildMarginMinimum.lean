import A211384Track22FiniteJointLossMildMarginDescent

/-!
# Counting the small and large prime divisors together
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_margin_six_minimum (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) (hq : 41≤q) (hq' : q≤43)
    (he : a (q*(z/5))≤1458*a d) (ht : d<q*(z/5))
    (hl : 5*((q*(z/5))/5)<d) (hu : q*(z/5)≤d+3) (ha : a d=modulus d) :
    4≤d.primeFactors.card ∨
    (3≤(jointMarginSet d).card ∧ ¬2∣d ∧ ¬3∣d) := by
  have hd' : d≠0 := (Nat.zero_lt_of_lt hl).ne'
  have hsub : jointMarginSet d⊆d.primeFactors := Finset.filter_subset _ _
  have hi {p : Nat} (hp : Nat.Prime p) (hpd : p∣d) (hp' : p≤3) :
      insert p (jointMarginSet d)⊆d.primeFactors ∧ p∉jointMarginSet d := by
    have hm := Nat.mem_primeFactors.mpr ⟨hp,hpd,hd'⟩
    exact ⟨Finset.insert_subset hm hsub,fun h=> Nat.not_lt_of_ge hp' (joint_margin_mem h).2.2⟩
  by_cases hn : 6∣d
  · obtain ⟨hh₂,h₂⟩ := hi (by decide : Nat.Prime 2) (by omega) (by decide)
    obtain ⟨hh₃,h₃⟩ := hi (by decide : Nat.Prime 3) (by omega) (by decide)
    have hc' := Finset.card_le_card (Finset.insert_subset
      (hh₂ (Finset.mem_insert_self 2 _)) hh₃)
    rw [Finset.card_insert_of_notMem (by simp [h₂]),Finset.card_insert_of_notMem h₃] at hc'
    have hv := h.joint_margin_six hz hs hf hh hd ho hc h₅ hq he ht hl hu ha hn hq'
    exact .inl (by omega)
  have hv := h.joint_margin_skip hz hs hf hh hd ho hc h₅ hq he ht hl hu ha hn
  by_cases h₂ : 2∣d
  · obtain ⟨h₁,h₂⟩ := hi (by decide : Nat.Prime 2) h₂ (by decide)
    have hc' := Finset.card_le_card h₁
    rw [Finset.card_insert_of_notMem h₂] at hc'
    exact .inl (by omega)
  by_cases h₃ : 3∣d
  · obtain ⟨h₁,h₃⟩ := hi (by decide : Nat.Prime 3) h₃ (by decide)
    have hc' := Finset.card_le_card h₁
    rw [Finset.card_insert_of_notMem h₃] at hc'
    exact .inl (by omega)
  exact .inr ⟨hv,h₂,h₃⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_margin_six_minimum
