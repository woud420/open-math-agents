import A211384Track22RecoverChainResult

/-!
# A large shift-triple jump or a linear upper bound and composite chains
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter Finset

theorem span_upper (hz : z ≤ i)
    (hs : ∀ t, z < t → t ≤ i → a t ≤ a (t-1)+k) :
    a i ≤ a z+(i-z)*k := by
  induction i, hz using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have hh := hs (i+1) (by omega) le_rfl
    have hv := ih (fun t ht hu => hs t ht (by omega))
    rw [show i+1-z=(i-z)+1 by omega,Nat.add_mul,Nat.one_mul]
    rw [Nat.add_sub_cancel] at hh
    omega

theorem FirstTie.triple_or_linear (h : FirstTie n z x y) :
    (∃ i, z < i ∧ i ≤ 2*z ∧ ShiftTriple i ∧ 4*a z < a i-a (i-1)) ∨
      Q 2 z ≤ 4*z+1 := by
  by_cases he : ∃ i, z < i ∧ i ≤ 2*z ∧ ShiftTriple i ∧ 4*a z < a i-a (i-1)
  · exact Or.inl he
  right
  have hz := h.after_two
  have hn := h.floor
  have hh : ∀ i, z < i → i ≤ 2*z → a i ≤ a (i-1)+4*a z := by
    intro i hi hu
    by_cases ht : ShiftTriple i
    · have := not_lt.mp (fun hj => he ⟨i,hi,hu,ht,hj⟩)
      omega
    exact (step_le (by omega)).trans (Nat.add_le_add_left
      (h.simple_modulus (by omega) (by omega) hu ht) _)
  have hv := span_upper (by omega : z ≤ 2*z) hh
  apply Nat.le_of_mul_le_mul_right _ (positive (show 0 < z by omega))
  rw [quot]
  exact hv.trans_eq (by rw [show 2*z-z=z by omega];ring)

theorem chain_or_return (e : ℕ) :
    ∀ᶠ z : ℕ in atTop, ∀ n q, SlowLoss n z q →
      (∃ i, z < i ∧ i ≤ 2*z ∧ ShiftTriple i ∧ 4*a z < a i-a (i-1) ∧
        ∀ v, 3*z ≤ v → v < 3*q → Q 2 i < Q 2 z ∧ Q 2 z < Q 2 v ∧
          (¬ Earlier n → Q 2 z < bothBounds n 2 i (Q 2 i) (v-i))) ∨
      (∃ T ⊆ apBand 3465 2194 z, z < 240*Nat.totient 3465*#T*(Nat.log 2 z+1) ∧
        ∀ p ∈ T, MarkPair n z (markS p) (markT p) ∧
          ShiftTriple (markS p) ∧ ShiftTriple (markT p) ∧
          ∀ j ≤ chainDepth e z, ChainJump (Q 3 (markS p)) (chainAt (markS p) j)) := by
  filter_upwards [chain_positive e (by decide : 0 < 3465) (by decide)
    (by decide : 2194%9=7) (by decide) (by decide : 0 < 5)] with z hz
  intro n q h
  have hh := h.high
  have hq := h.wide
  rcases h.first.triple_or_linear with ⟨i,hl,hu,hs,hg⟩ | ht
  · left
    refine ⟨i,hl,hu,hs,hg,fun v hv hw => ?_⟩
    obtain ⟨hi,_,he⟩ := h.first.binary_band hl (by omega) hv hw
    exact ⟨hi.trans h.drop,he,fun h' => (h.first.all_returns hl
      (by omega) hv hw h').2.1⟩
  right
  obtain ⟨T,ht',hs,hv⟩ := hz n q h (by omega)
  refine ⟨T,ht',hs,fun p hp => ?_⟩
  obtain ⟨hu,hw⟩ := hv p hp
  obtain ⟨ha,hb⟩ := mark_factors (ap_position (by omega) (ht' hp)).2.2.2
  exact ⟨hu,ha,hb,hw⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.span_upper
#print axioms A211384Rounding.LastFall.FirstTie.triple_or_linear
#print axioms A211384Rounding.LastFall.chain_or_return
