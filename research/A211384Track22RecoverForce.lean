import A211384Track22RecoverCut

/-!
# A quadratic failure forces a large jump with overlapping prime intervals
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem step_pigeon (hw : 0 < w) (hc : 2 ≤ a w)
    (hi : a w*a w < a (2*w)) :
    ∃ j, w < j ∧ j ≤ 2*w ∧ a w*a w < 2*w*(a j-a (j-1)) := by
  by_contra! he
  have ht : ∀ t : ℕ, t ≤ w → 2*w*a (w+t) ≤ 2*w*a w+t*(a w*a w) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro hl
      have hh := ih (by omega)
      have hg := he (w+t+1) (by omega) (by omega)
      rw [Nat.add_sub_cancel,Nat.mul_sub] at hg
      rw [←Nat.add_assoc,Nat.succ_mul t]
      omega
  have hg := ht w (le_refl _)
  rw [show w+w=2*w by omega,Nat.mul_comm 2 w,Nat.mul_assoc,Nat.mul_assoc w 2,
    ←Nat.mul_add] at hg
  have hk := Nat.le_of_mul_le_mul_left hg hw
  rw [Nat.mul_comm w 2] at hk
  have hs := Nat.mul_le_mul_right (a w) hc
  omega

theorem crowded_jump (h : Prior n) (hw : 2^37 ≤ w) (hn : w < n)
    (hi : a w*a w < a (2*w)) :
    ∃ p x r s, w < p*x ∧ p*x ≤ 2*w ∧ TieLeast p (p*x) ∧
      Factor x r ∧ Factor x s ∧ p < s ∧ s < r ∧ r < p*s ∧
      a w*a w < 2*w*(a (p*x)-a (p*x-1)) := by
  obtain ⟨j,hh,ht,hg⟩ := step_pigeon (by omega : 0 < w) (by have := above (by omega : 1 < w);omega) hi
  obtain ⟨p,x,rfl,hp⟩ := tie_least_exists (show 1 < j by omega)
  have hx := Nat.pos_of_mul_pos_left (by omega : 0 < p*x)
  have hs : ¬Apart p x := by
    intro ha
    have hl := apart_bound h hp hx ht hw hn ha
    have he := step_le (show 3 ≤ p*x by omega)
    exact hg.not_ge ((Nat.mul_le_mul_left _ (by omega : a (p*x)-a (p*x-1) ≤ modulus (p*x))).trans hl)
  unfold Apart at hs
  push Not at hs
  obtain ⟨r,s,hr,hs,h₁,h₂,h₃⟩ := hs
  exact ⟨p,x,r,s,hh,ht,hp,hr,hs,h₁,h₂,h₃,hg⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.step_pigeon
#print axioms A211384Rounding.LastFall.crowded_jump
