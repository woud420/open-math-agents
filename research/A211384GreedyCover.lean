import A211384GreedyRanges

/-!
# Splitting candidate intervals across gaps in a congruence class
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


def period (n : ℕ) := M n*M (n-1)

inductive Checked (i n : ℕ) : Bounds → Prop where
  | rejected {I : Bounds} {t : ℕ} : rejects i n I t → Checked i n I
  | split {l h x : ℕ} : meets n x → Checked i n ⟨l,x⟩ →
      Checked i n ⟨x+period n,h⟩ → Checked i n ⟨l,h⟩

theorem checked_descent {n i : ℕ} {I : Bounds} (hi : 26≤ i) (hl : i < n)
    (hu : Bad n) (hx : I.contains (a n)) (hc : Checked i n I) : Earlier n := by
  induction hc with
  | rejected hf => exact range_descent hi hu hx hf
  | @split l h x h₀ _ _ ih ih' =>
    rcases le_or_gt (a n) x with h'|h'
    · exact ih ⟨hx.1,h'⟩
    exact ih' ⟨separation (unit_coprime (by omega) hu) h₀ (meeting (by omega) hu) h',hx.2⟩

def initial_window (i n : ℕ) : Bounds :=
  ⟨(forward i (n-1)).lo+1,(forward i (n-1)).hi+1⟩

theorem initial_sound {n i : ℕ} (hu : Bad n) (hi : 26≤ i) (hl : i < n)
    (hm : ¬Earlier n) : (initial_window i n).contains (a n) := by
  obtain ⟨h₀,h₁⟩ := forward_sound hi (show i ≤ n-1 by omega) (by omega) hm
  rw [hu.2.2.2.2]
  exact ⟨Nat.add_le_add_right h₀ 1,Nat.add_le_add_right h₁ 1⟩

theorem cover_descent {n i l h : ℕ} (hi : 26≤ i) (hl : i < n) (hu : Bad n)
    (hm : meets n l) (hm' : meets n h)
    (h₀ : l<(initial_window i n).lo+period n)
    (h₁ : (initial_window i n).hi < h+period n)
    (hc : Checked i n ⟨l,h⟩) : Earlier n := by
  by_contra hmin
  have h₂ := initial_sound hu hi hl hmin
  have h₃ := meeting (by omega) hu
  have h₄ := unit_coprime (by omega) hu
  unfold period at h₀ h₁
  unfold Bounds.contains at h₂
  apply hmin
  apply checked_descent hi hl hu _ hc
  constructor
  · change l≤a n
    by_contra! h'
    have := separation h₄ h₃ hm h'
    omega
  change a n≤h
  by_contra! h'
  have := separation h₄ hm' h₃ h'
  omega

#print axioms checked_descent
#print axioms cover_descent
end A211384Greedy
