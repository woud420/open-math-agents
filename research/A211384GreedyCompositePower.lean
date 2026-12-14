import A211384GreedyCompositeScan

/-!
# Composite bases at arbitrary exponents
-/

namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

theorem composite_clue {n d : ℕ} (hd : 2≤d) (hb : d≤10000)
    (hc : ¬d.Prime) (hu : Bad n) :
    (d%2=0 → (d≤2236 → d≠822 → d≠1998 → d^4∣n → d^2-1∣n-1 → False) ∧
      (d^4∣n → d^4-1∣n-1 → False)) ∧
    (d%2≠0 → (d^2∣n → d^2-1∣n-1 → False) ∧
      (d^3∣n → d^3-1∣n-1 → False) ∧
      (d≠3481 → d^5∣n → d-1∣n-1 → False)) := by
  have h := scan_at checked10001 hd (by omega) hc (by omega)
  unfold gate at h
  split at h
  next he =>
    refine ⟨fun _ => ?_,fun h' => False.elim (h' he)⟩
    split at h
    next =>
      exact ⟨fun _ _ _ hx hy => conflict_sound h hx hy hu,
        fun hx hy => conflict_sound h hx
          ((Nat.pow_sub_one_dvd_pow_sub_one d (by decide : 2∣4)).trans hy) hu⟩
    next he' =>
      exact ⟨fun h₁ h₂ h₃ => False.elim (he' ⟨h₁,h₂,h₃⟩),
        fun hx hy => conflict_sound h hx hy hu⟩
  next he =>
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
    refine ⟨fun h' => False.elim (he h'),fun _ =>
      ⟨fun hx hy => conflict_sound h.1.1 hx hy hu,
      fun hx hy => conflict_sound h.1.2 hx hy hu,?_⟩⟩
    intro hn hx hy
    exact conflict_sound (h.2.resolve_left hn) hx (by simpa using hy) hu

theorem composite_power {d k : ℕ} (hd : 2≤d) (hb : d≤10000)
    (hc : ¬d.Prime) (hk : 2≤k) (hu : Bad (d^k)) :
    (d%2=0 ∧ ¬4∣k ∧ (d≤2236 → 2∣k → d=822 ∨ d=1998)) ∨
      (d=3481 ∧ ¬2∣k ∧ ¬3∣k) := by
  have h := composite_clue hd hb hc hu
  by_cases he : d%2=0
  · obtain ⟨h₁,h₂⟩ := h.1 he
    refine .inl ⟨he,fun h' => h₂ (pow_dvd_pow _ (Nat.le_of_dvd (by omega) h'))
      (Nat.pow_sub_one_dvd_pow_sub_one d h'),?_⟩
    intro hl he'
    have h₃ : 4≤k := by
      by_contra! h'
      have hk' : k=2 := by omega
      subst k
      exact bounded _ ((Nat.pow_le_pow_left hl 2).trans (by decide)) hu
    by_contra! hn
    exact h₁ hl hn.1 hn.2 (pow_dvd_pow _ h₃) (Nat.pow_sub_one_dvd_pow_sub_one d he')
  obtain ⟨h₁,h₂,h₃⟩ := h.2 he
  have h₄ : ¬2∣k := fun h' => h₁ (pow_dvd_pow _ hk) (Nat.pow_sub_one_dvd_pow_sub_one d h')
  have h₅ : ¬3∣k := fun h' => h₂ (pow_dvd_pow _ (by omega)) (Nat.pow_sub_one_dvd_pow_sub_one d h')
  have h₆ : d-1∣d^k-1 := by simpa using Nat.pow_sub_one_dvd_pow_sub_one d (one_dvd k)
  exact .inr ⟨by by_contra h';exact h₃ h' (pow_dvd_pow _ (by omega)) h₆,h₄,h₅⟩

#print axioms composite_clue
#print axioms composite_power
end A211384GreedyTable.Fifth
