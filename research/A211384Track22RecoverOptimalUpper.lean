import A211384Track22RecoverOptimalTwin

/-!
# The upper endpoint of a twin pair cannot flank an integral multiple of the base
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem BestTie.twin_band (h : BestTie n z x (x+2)) (_hp : x.Prime)
    (hq : (x+2).Prime) : 3*z < x+1 ∧ x+1 < 4*z := by
  have hz := h.after_two
  have hx := h.left
  have hy := h.right
  have hb := h.box
  have hf := prime_step (prime_iff.mpr hq) (by omega)
  rw [show x+2-1=x+1 by omega] at hf
  have hg := positive (by omega : 0 < z)
  have ha : 3*z < x+2 := by
    by_contra! he
    have := (Nat.dvd_prime hq).mp (show 3 ∣ x+2 from ⟨z,by omega⟩)
    omega
  have hh := (h.free_three ha hz).2.2
  have hl : 3*z < x+1 := by
    by_contra! he
    have := term_mono he
    omega
  refine ⟨hl,?_⟩
  by_contra! he
  have he' : x+1=4*z := by omega
  have sw : FirstTie n z (x+2) x := by
    refine ⟨⟨h.base,by omega,by omega,?_,?_⟩,h.late,h.before,h.last⟩
    · rw [Nat.mul_comm];exact h.fit
    rw [Nat.mul_comm (a (x+2))];exact h.contact
  have := sw.box
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.twin_band
