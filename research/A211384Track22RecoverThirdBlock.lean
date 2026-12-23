import A211384Track22RecoverThirdTransfer

/-!
# A jump spanning three steps forces a multiplier at most twenty two
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem small_three (hn : 9 ≤ n) (hh : 8*a (n-6) < 7*a (n-3)) :
    ∃ i, n-5 ≤ i ∧ i ≤ n-3 ∧ multiplier i ≤ 22 := by
  by_contra he
  have bound (i : ℕ) (hl : n-5 ≤ i) (hr : i ≤ n-3) :
      22*a i ≤ 23*a (i-1) :=
    le_of_not_gt (fun hg => he ⟨i,hl,hr,multiplier_less (by omega) hg⟩)
  have h₁ := bound (n-5) (by omega) (by omega)
  have h₂ := bound (n-4) (by omega) (by omega)
  have h₃ := bound (n-3) (by omega) (by omega)
  rw [show n-5-1=n-6 by omega] at h₁
  rw [show n-4-1=n-5 by omega] at h₂
  rw [show n-3-1=n-4 by omega] at h₃
  omega

theorem FirstTie.third_block (h : FirstTie n z (2*z) (3*z))
    (hd : Q 2 (3*z) < Q 2 z) (hp : z.Prime) (hz : 4419 ≤ z)
    (hu : Q 2 z < Q 2 (3*z-1)) (hf : Q 3 (z-1)+3=Q 3 z)
    (ht : Q 3 (2*(z-1)) ≤ Q 3 (2*z-1)) :
    multiplier (2*z-1) ≤ 7 ∧
    ∃ i, n-5 ≤ i ∧ i ≤ n-3 ∧ multiplier i ≤ 22 := by
  have hn := h.corner.1
  obtain ⟨ha,hb⟩ := h.third_small hd hp hz hu hf ht
  exact ⟨ha,small_three (by omega) hb⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.small_three
#print axioms A211384Rounding.LastFall.FirstTie.third_block
