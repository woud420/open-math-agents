import A211384Track22RecoverThirdDigit

/-!
# A tripling decrease or six possible earlier quotient ratios
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.third_choice (h : FirstTie n z (2*z) (3*z))
    (hd : Q 2 (3*z) < Q 2 z) (hp : z.Prime) (hz : 150 ≤ z)
    (hu : Q 2 z < Q 2 (3*z-1)) (hf : Q 3 (z-1)+3=Q 3 z)
    (ht : Q 3 (2*(z-1)) ≤ Q 3 (2*z-1)) :
    7*Q 2 (z-1) < 6*Q 2 z ∧
    Q 2 (3*(z-1)) ≤ Q 2 (z-1)+3 ∧
    (3*Q 2 (z-1)=Q 3 (z-1) ∨ 5*Q 2 (z-1)=Q 3 (z-1) ∨
      5*Q 2 (z-1)=2*Q 3 (z-1) ∨ 7*Q 2 (z-1)=Q 3 (z-1) ∨
      7*Q 2 (z-1)=2*Q 3 (z-1) ∨ 7*Q 2 (z-1)=3*Q 3 (z-1)) := by
  have hb := (h.jump_forced hd hp hz hu hf).1
  obtain ⟨hc,hi,_⟩ := h.before_six (by omega : 2 < z-1) (by omega)
  have hv := hf.trans ((h.strict_six hd).six_extra hp hz hu).2.1
  have hs := (h.third_band hd hp hz hu hf).2
  obtain ⟨hl,hg,hr,ha,he⟩ := near_digit hb hc hv hi (ht.trans hs)
    (ratio_swap (by omega : 0 < z-1))
  exact ⟨ha,by omega,third_choices (by omega) hl hg hr he⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.third_choice
