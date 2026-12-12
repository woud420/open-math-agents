import A211384Sound

/-! # Counting the remaining prime pairs without trusting a list -/

namespace A211384Pairs
open A211384Certificate Finset
set_option maxRecDepth 54000
set_option maxHeartbeats 8000000

def candidates (k : ℕ) : Finset ℕ :=
  (range k).filter fun i => (50021 + 6*i).Prime ∧ (100043 + 12*i).Prime

private def tally : ℕ → ℕ
  | 0 => 0
  | i+1 => tally i + if prime (50021 + 6*i) && prime (100043 + 12*i) then 1 else 0

private theorem tally_spec {i : ℕ} (hi : i ≤ 12497) : tally i = (candidates i).card := by
  induction i with
  | zero => simp [tally,candidates]
  | succ i ih =>
    rw [tally, ih (by omega)]
    have hn : i ∉ candidates i := by simp [candidates]
    have h : candidates (i+1) = if (50021 + 6*i).Prime ∧ (100043 + 12*i).Prime then
        insert i (candidates i) else candidates i := by
      simp only [candidates,range_add_one,filter_insert]
    rw [h]
    simp only [Bool.and_eq_true, prime_iff (by omega : 50021 + 6*i ≤ 250000),
      prime_iff (by omega : 100043 + 12*i ≤ 250000)]
    split <;> simp [hn]

theorem count : (candidates 12497).card = 741 := by
  rw [← tally_spec le_rfl]
  decide +kernel

theorem mem_iff {p : ℕ} :
    (∃ i ∈ candidates 12497, p = 100043 + 12*i) ↔
    100043 ≤ p ∧ p ≤ 250000 ∧ p%12 = 11 ∧ p.Prime ∧ ((p-1)/2).Prime := by
  simp only [candidates, mem_filter, mem_range]
  constructor
  · rintro ⟨i,⟨hi,hb,hp⟩,rfl⟩
    refine ⟨by omega,by omega,by omega,hp,?_⟩
    rwa [show (100043+12*i-1)/2 = 50021+6*i by omega]
  · rintro ⟨hl,hu,hr,hp,hb⟩
    let i := (p-100043)/12
    have he : p = 100043+12*i := by unfold i; omega
    have he' : (p-1)/2 = 50021+6*i := by omega
    rw [he'] at hb
    exact ⟨i,⟨by omega,hb, he ▸ hp⟩,he⟩

end A211384Pairs
