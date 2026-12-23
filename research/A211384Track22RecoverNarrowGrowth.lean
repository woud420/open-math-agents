import A211384Track22RecoverNarrowSeeds

/-!
# A lower bound on the jump between two slow intervals
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem jump_share (hx : x < y) (hh : b < c*(a y-a x)) :
    ∃ i, x < i ∧ i ≤ y ∧ b < (y-x)*c*(a i-a (i-1)) := by
  by_contra! he
  have hs (i : ℕ) (hl : x ≤ i) (hu : i ≤ y) :
      (y-x)*c*(a i-a x) ≤ (i-x)*b := by
    induction i,hl using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      have ht := he (i+1) (by omega) hu
      rw [Nat.add_sub_cancel] at ht
      have hv := ih (by omega)
      have hm := term_mono hi
      have hn := increases i
      rw [show a (i+1)-a x=(a (i+1)-a i)+(a i-a x) by omega,
        Nat.mul_add,show i+1-x=(i-x)+1 by omega,Nat.add_mul,Nat.one_mul]
      omega
  have hb := hs y hx.le le_rfl
  rw [Nat.mul_assoc] at hb
  exact hh.not_ge (Nat.le_of_mul_le_mul_left hb (by omega))

theorem FirstTilt.fast_window (h : FirstTilt n z x y)
    (hq : 150 ≤ q) (ht : 2*q < n)
    (hs : a t < 13*a q) :
    ∃ i, t < i ∧ i ≤ 2*q ∧ a (2*q) < 3*(2*q-t)*(a i-a (i-1)) := by
  have hu := h.by_two hq ht
  have hv := positive (show 0 < q by omega)
  have hk : t < 2*q := by
    by_contra! he
    have := term_mono he
    omega
  obtain ⟨i,h₁,h₂,h₃⟩ := jump_share hk (by omega : a (2*q) < 3*(a (2*q)-a t))
  rw [Nat.mul_comm _ 3] at h₃
  exact ⟨i,h₁,h₂,h₃⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.jump_share
#print axioms A211384Rounding.LastFall.FirstTilt.fast_window
