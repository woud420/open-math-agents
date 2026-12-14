import A211384GreedyReverse

/-!
# A failed backward check locates an earlier unit step
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


def Failure (n x t : ℕ) : Prop :=
  let i := n-1-t
  let I := rewind n x t
  I.hi < I.lo ∨
    ∃ j, 26≤j ∧ j≤ i ∧
      (I.hi<a j+(i-j)+(i/2-j/2) ∨ a j+cost j (i-j) < I.lo)

theorem rewind_sound {n x : ℕ} (hu : Bad n) (hx : x=a n) {t : ℕ} (ht : 25+t<n) :
    (rewind n x t).contains (a (n-1-t)) ∨ ∃ i, n-1-t < i ∧ i < n ∧ Bad i := by
  induction t with
  | zero =>
    left
    rw [rewind,hx,hu.2.2.2.2]
    simp [Bounds.contains]
  | succ t ih =>
    rcases ih (by omega) with h|⟨i,hi,hi',h⟩
    · rcases back_step (by omega : 26≤n-1-t) h with h₀|h₀
      · exact .inr ⟨n-1-t,by omega,by omega,h₀⟩
      left
      rw [rewind,show n-1-(t+1)=n-1-t-1 by omega]
      exact h₀
    exact .inr ⟨i,by omega,hi',h⟩

theorem rewind_descent {n x t : ℕ} (hu : Bad n) (hx : x=a n) (ht : 25+t<n)
    (hf : Failure n x t) : Earlier n := by
  by_contra hm
  have h := (rewind_sound hu hx ht).resolve_right
    (by rintro ⟨i,_,hi,h⟩; exact hm ⟨i,hi,h⟩)
  unfold Bounds.contains at h
  rcases hf with h₀|⟨j,hj,hj',h₀⟩
  · omega
  have h₁ := jump_count hj hm (l:=n-1-t-j) (by omega)
  have h₂ := cost_bound (show 2≤j by omega) (n-1-t-j)
  rw [Nat.add_sub_of_le hj'] at h₁ h₂
  omega

theorem rewind_pinned {n i x t : ℕ} (hi : 26≤ i) (hl : i < n)
    (hu : Bad n) (ht : 25+t<n) (hx : meets n x)
    (h₀ : x<a i+M n*M (n-1))
    (h₁ : a i+cost i (n-1-i)+1<x+M n*M (n-1))
    (hf : Failure n x t) : Earlier n := by
  have h := pin_meeting (by omega) hu hx (increasing hl).le
    (greedy_ceiling (by omega) hl hu) h₀ h₁
  exact rewind_descent hu h.symm ht hf

#print axioms rewind_sound
#print axioms rewind_pinned
end A211384Greedy
