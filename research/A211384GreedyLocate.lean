import A211384GreedyBarrier

/-!
# Locate an earlier counterexample at the first failed rounding bound
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem below_barrier {i t : ℕ} (hi : 26≤ i) (hl : a (i+t)<barrier i t) :
    ∃ j, i < j ∧ j≤ i+t ∧ Bad j ∧
      (∀ s, i+s<j → barrier i s=a (i+s)) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
   cases t with
   | zero => simp [barrier] at hl
   | succ t =>
    have h₀ : i+t+1=i+(t+1) := by omega
    by_cases h : ∃ s≤t, a (i+s)<barrier i s
    · obtain ⟨s,hs,hf⟩ := h
      obtain ⟨j,h₁,h₂,h₃,h₄⟩ := ih s (by omega) hf
      exact ⟨j,h₁,by omega,h₃,h₄⟩
    push Not at h
    have ht := h t le_rfl
    have h₁ : a (i+t)+reserve (i+t+1)>a (i+t+1) := by
      by_contra! hn
      rw [barrier,←h₀] at hl
      refine hl.not_ge (round_ge (pos _ (by omega)) (modulus_dvd (by omega)) ?_)
      have : 0<reserve (i+t+1) := by unfold reserve;split <;> omega
      omega
    have h₂ := increasing (show i+t < i+t+1 by omega)
    unfold reserve at h₁
    split at h₁
    · omega
    next hc =>
      refine ⟨i+t+1,by omega,by omega,⟨by omega,hc,by omega,by omega,?_⟩,?_⟩
      · rw [Nat.add_sub_cancel]
        omega
      intro s hs
      refine le_antisymm (h s (by omega)) ?_
      clear hs
      induction s with
      | zero => simp [barrier]
      | succ s ihs =>
        rw [←Nat.add_assoc i s 1,recurrence (i+s+1) (by omega),
          Nat.add_sub_cancel,barrier]
        exact Nat.mul_le_mul_right _
          (Nat.succ_le_succ (Nat.div_le_div_right (ihs.trans (Nat.le_add_right ..))))

theorem locate {i n x : ℕ} (hi : 26≤ i) (hl : i < n) (hu : Bad n)
    (hx : meets n x) (hs : x ≤ barrier i (n-1-i))
    (hb : a i + cost i (n-1-i) + 1 < x+M n*M (n-1)) :
    ∃ j, i < j ∧ j < n ∧ Bad j ∧
      (∀ s, i+s<j → barrier i s=a (i+s)) := by
  have h₀ : a n≤x := by
    by_contra! h
    have := separation (unit_coprime (by omega) hu) hx (meeting (by omega) hu) h
    have := greedy_ceiling (by omega : 2≤ i) hl hu
    omega
  have h₁ := hu.2.2.2.2
  have h₂ : a (i+(n-1-i)) < barrier i (n-1-i) := by
    rw [show i+(n-1-i)=n-1 by omega]
    omega
  obtain ⟨j,h₃,h₄,h₅,h₆⟩ := below_barrier hi h₂
  exact ⟨j,h₃,by omega,h₅,h₆⟩

#print axioms below_barrier
#print axioms locate
end A211384Greedy
