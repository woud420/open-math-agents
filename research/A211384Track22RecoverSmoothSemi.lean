import A211384Track22RecoverSmoothShort

/-!
# The only possible small prime in a semiprime after three times the cofactor
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem BestTie.smooth_semi (h : BestTie n z x (x+2))
    (hp : x.Prime) (hq : (x+2).Prime) (hb : 4419 ≤ b)
    (he : x+1=2*3*b) (hc : cover 2 3 (3*b))
    (hu : p.Prime) (hv : q.Prime) (hl : p ≤ q) (hf : p*q=3*b+1) :
    p=5 ∧ ¬144 ∣ x+1 ∧ 5 ∣ 3*b+1 ∧ ¬64 ∣ x+1 := by
  have ht := h.floor
  have hh := (h.center_cover hp hq (by omega) he hc).1
  have hi := h.center_price hp hq hh
  have hg := (h.smooth_cost hp hq (by omega) he hc).2.1
  have ha := step_le (show 3 ≤ 3*b+1 by omega)
  rw [Nat.add_sub_cancel] at ha
  have hm := semi_mod (prime_iff.mpr hu) (prime_iff.mpr hv)
  rw [hf] at hm
  have hd : p < 7 := by
    by_contra! hw
    have := h.smooth_short hb (by omega) hw hl hf
    omega
  have hs := hu.two_le
  have hj : p=2 ∨ p=3 ∨ p=5 := by
    interval_cases p <;> omega
  have hj' : p=5 := by
    rcases hj with h₁|h₁|h₁ <;> rw [h₁] at hf <;> omega
  rw [hj'] at hf
  have ho : 10 ∣ x+3 := ⟨q,by omega⟩
  refine ⟨hj',fun h₁ => (h.center_residue hp hq hh).2.1 h₁ ho,⟨q,hf.symm⟩,?_⟩
  intro hk
  exact check_factor_obstruction h hp hq hh hk ho (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.smooth_semi
