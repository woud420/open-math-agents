import A211384Track22ActualPath

/-!
# A decrease on one prescribed row or an earlier two-factor comparison
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def Turns (b i k : ℕ) := ∀ j, i ≤ j → j+1 < 2*k → R b j ≤ R b (j+1)

theorem Turns.mono (h : Turns b i k) (hl : i ≤ l) (hr : l ≤ r) (hu : r < 2*k) :
    R b l ≤ R b r := by
  induction r with
  | zero =>
    have he : l = 0 := by omega
    rw [he]
  | succ r ih =>
    by_cases hh : l=r+1
    · rw [hh]
    exact (ih (by omega) (by omega)).trans (h r (by omega) hu)

theorem Turns.propagate (h : Turns b i k) (hb : 0 < b) (hi : 1 ≤ i) (hk : i ≤ k)
    (hc : c*a (b^(i+1)) < R b i^(i-1)) :
    Good b c k := by
  have aux (j : ℕ) (hl : i ≤ j) (hu : j ≤ k) : Good b c j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases he : i=j+1
      · rw [←he]
        exact start hb hi (fun m hm hu' => h.mono (Nat.le_refl _) hm.le (by omega)) hc
      apply (ih (by omega) (by omega)).succ hb
      rw [Nat.pow_two]
      exact Nat.mul_le_mul (h.mono (by omega) (by omega) (by omega))
        (h.mono (by omega) (by omega) (by omega))
  exact aux k hk (Nat.le_refl _)

theorem fall (hb : 1 < b) (hi : 1 ≤ i) (hx : b^i ≤ x)
    (hc : c*a (b^(i+1)) < R b i^(i-1)) (hs : a (x^2) ≤ c*a x^2) :
    ∃ j, i ≤ j ∧ j+1 < 2*Nat.log b x ∧
      b^(j+2) ≤ x^2 ∧ Q b (b*(b^j)) < Q b (b^j) := by
  have hv := Nat.le_log_of_pow_le hb hx
  have hu := Nat.pow_log_le_self b (show x ≠ 0 from (Nat.lt_of_lt_of_le
    (Nat.pow_pos (by omega : 0 < b)) hx).ne')
  have he : ¬ Turns b i (Nat.log b x) := by
    intro h
    exact hs.not_gt ((h.propagate (by omega) hi hv hc).square hu
      (Nat.lt_pow_succ_log_self hb x).le)
  have hg : ∃ j, i ≤ j ∧ j+1 < 2*Nat.log b x ∧ R b (j+1) < R b j := by
    apply Classical.byContradiction
    intro g
    exact he fun j hj ht => Nat.le_of_not_lt fun hh => g ⟨j,hj,ht,hh⟩
  obtain ⟨j,hj,h₁,h₂⟩ := hg
  have h₃ : b^(j+2) ≤ (b^(Nat.log b x))^2 := by
    rw [←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨j,hj,h₁,h₃.trans (Nat.pow_le_pow_left hu 2),?_⟩
  rw [←Nat.pow_succ']
  exact h₂

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.Turns.mono
#print axioms A211384Rounding.LastFall.Turns.propagate
#print axioms A211384Rounding.LastFall.fall
