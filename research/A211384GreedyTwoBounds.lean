import A211384GreedySingleSplit

/-!
# Two independently chosen backward depths suffice
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem lower_exclusion {n x t : ℕ} (hu : Bad n) (ht : 25+t<n)
    (hb : a (n-1-t)<(rewind n x t).lo) : a n < x := by
  by_contra! h
  have h₀ : ∀ s≤t, (rewind n x s).lo≤a (n-1-s) := by
    intro s hs
    induction s with
    | zero =>
      rw [rewind,Nat.sub_zero]
      have := hu.2.2.2.2
      dsimp
      omega
    | succ s ih =>
      have h₁ := ih (by omega)
      have h₂ := greedy (n-1-s) (by omega)
      rw [rewind,show n-1-(s+1)=n-1-s-1 by omega,back]
      exact (up_le (modulus_pos (by omega)) (modulus_dvd (by omega))).mpr (by omega)
  exact hb.not_ge (h₀ t le_rfl)

theorem gap_descent {n x t u : ℕ} (hu : Bad n) (hx : meets n x)
    (ht : 25+t<n) (hu' : 25+u<n)
    (hb : (rewind n x t).hi<a (n-1-t))
    (hb' : a (n-1-u)<(rewind n (x+period n) u).lo) :
    ∃ i, n-1-t < i ∧ i < n ∧ Bad i := by
  have h₀ := lower_exclusion hu hu' hb'
  have h₁ : a n≤x := by
    by_contra! h'
    exact h₀.not_ge (separation (unit_coprime (by omega) hu) hx (meeting (by omega) hu) h')
  by_contra hn
  have h₂ : ∀ s≤t, a (n-1-s)≤(rewind n x s).hi := by
    intro s hs
    induction s with
    | zero =>
      rw [rewind,Nat.sub_zero]
      have := hu.2.2.2.2
      dsimp
      omega
    | succ s ih =>
      have h₃ := ih (by omega)
      have h₄ : a (n-1-s-1)+reserve (n-1-s) ≤ a (n-1-s) := by
        have := increasing (show n-1-s-1<n-1-s by omega)
        unfold reserve
        split
        · omega
        next hc =>
          by_contra! h
          exact hn ⟨n-1-s,by omega,by omega,by omega,hc,by omega,by omega,by omega⟩
      rw [rewind,show n-1-(s+1)=n-1-s-1 by omega,back]
      exact (le_down (modulus_pos (by omega)) (modulus_dvd (by omega))).mpr (by omega)
  exact hb.not_ge (h₂ t le_rfl)

#print axioms lower_exclusion
#print axioms gap_descent
end A211384Greedy
