import A211384Track22RecoverThirdLimit

/-!
# Bounds at the predecessor with no assumption on its number of prime factors
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.third_limit (h : FirstTie n z (2*z) (3*z))
    (hd : Q 2 (3*z) < Q 2 z) (hp : z.Prime) (hz : 4419 ≤ z)
    (hu : Q 2 z < Q 2 (3*z-1)) (hf : Q 3 (z-1)+3=Q 3 z) :
    multiplier (2*z-1) ≤ Q 3 (2*(z-1))-Q 3 (2*z-1)+11 ∧
    (Q 3 (2*z-1) < Q 3 (2*z-2) ∨
      (multiplier (2*z-1) ≤ 7 ∧
        ∃ i, n-5 ≤ i ∧ i ≤ n-3 ∧ multiplier i ≤ 22)) := by
  refine ⟨first_delta_bound hp (by omega) (h.third_delta hd hp hz hu hf),?_⟩
  rw [show 2*z-2=2*(z-1) by omega]
  exact or_iff_not_imp_left.mpr (fun he => h.third_block hd hp hz hu hf (le_of_not_gt he))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.third_limit
