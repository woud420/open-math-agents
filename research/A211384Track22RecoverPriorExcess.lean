import A211384Track22RecoverPriorRoot

/-!
# An exceptional factor larger than every fixed power of the full base
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter Finset

theorem prior_large_factor (m : ℕ) :
    ∀ᶠ z : ℕ in atTop, ∀ p q, Peak p q z →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1) < 2*(slots p q z+1) → 3 ≤ p →
      ∃ r ∈ z.primeFactors, r ≠ p ∧ r ≤ p^rootIndex p z ∧ z^m < spanRisePart p z r := by
  filter_upwards [prior_root (2*m),eventually_ge_atTop 27] with z hw hz
  intro p q h hs hf hh hp
  let k := rootIndex p z
  have hk : 2 ≤ k := by unfold k rootIndex;omega
  have hv := Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega : 0 < p)
    (Nat.zero_lt_of_lt h.pair.right.large))
  have ha := hw _ h.before hv
  by_contra! hn
  let D := ∏ r ∈ rungFront p z k, spanRisePart p z r
  have hd : 0 < D := prod_pos (fun _ hr => Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (positive (Nat.mul_pos (by omega : 0 < p) (tie_mass_div (mem_filter.mp hr).1).1)))
  have hu : RungEarly p z k D := by
    intro r hr ht he
    exact (residual_spec (positive (Nat.mul_pos (by omega : 0 < p)
      (tie_mass_div hr).1))).mp (dvd_prod_of_mem _ (mem_filter.mpr ⟨hr,ht,he⟩))
  have hb : D ≤ (z^m)^#z.primeFactors := by
    refine le_trans ?_ (Nat.pow_le_pow_right (Nat.pow_pos (by omega : 0 < z))
      (card_le_card (show rungFront p z k ⊆ z.primeFactors from filter_subset _ _)))
    rw [←prod_const]
    exact prod_le_prod' fun r hr => by
      obtain ⟨hv,hw,he⟩ := mem_filter.mp hr
      exact hn r hv he hw
  have hd' : D^2 ≤ a (Nat.sqrt z) := by
    apply le_trans (Nat.pow_le_pow_left hb _)
    rw [←Nat.pow_mul,←Nat.pow_mul,show m*(#z.primeFactors*2)=2*m*#z.primeFactors by ring]
    exact ha.le
  have hh' : (1*D)^k ≤ a (Nat.sqrt z)^(1*k-1) := by
    rw [Nat.one_mul,Nat.one_mul]
    apply le_trans _ (Nat.pow_le_pow_left hd' _)
    rw [←Nat.pow_mul]
    exact Nat.pow_le_pow_right hd (by omega)
  have he := h.root_packet hz hs hf hh hp (by omega : 0 < k) hu hd
    (u:=1) (c:=1) (by rw [Nat.pow_one,Nat.one_mul];exact h.root_free hz hs hf hh hp)
    (by omega) hh'
  rw [Nat.one_mul] at he
  have he' : RungPanel z (p^k) (p^k) k := he
  exact (rootIndex_size hp).not_ge (he'.size (by omega))

theorem prior_large_descent (m : ℕ) :
    ∀ᶠ z : ℕ in atTop, ∀ p q, Peak p q z → ¬z.Prime →
      (test p q z).oneSided (a (z-1)+2) → a (z-1) < 2*(slots p q z+1) → 3 ≤ p →
      (∀ r ∈ z.primeFactors, r ≠ p → r ≤ p^rootIndex p z → spanRisePart p z r ≤ z^m) →
      FailedComposite p q z ∧ Earlier (p*q*z) := by
  filter_upwards [prior_large_factor m,eventually_ge_atTop 27] with z hw hz
  intro p q h hc hs hh hp he
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨r,hr,ht,hl,hv⟩ := hw _ _ h hs hf hh hp
  exact hv.not_ge (he _ hr ht hl)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.prior_large_factor
#print axioms A211384Rounding.LastFall.prior_large_descent
