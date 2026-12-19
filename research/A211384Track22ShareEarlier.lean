import A211384Track22ShareSieve
import A211384Track22Bridge

/-!
# A smaller counterexample in the original statement under the shared bound
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option exponentiation.threshold 600001 in
theorem Peak.share_earlier (h : Peak p q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hp : 12*(max (6*z) 10000000000)^600000≤p) (hl : p≤q)
    (hs : share p q z (a (z-1)+2)) :
    ∃ j, j<p*q*z ∧ 1<j ∧ ¬Nat.Prime j ∧ j≠10 ∧ j≠25 ∧
      OMA.S_oeis_a211384.a j=OMA.S_oeis_a211384.a (j-1)+1 := by
  have hf := h.share_sieve (by omega) (Nat.le_max_left (6*z) 10000000000)
    (Nat.le_max_right ..) (by omega) (by omega) hs
  exact composite_from_failure h hz (Nat.le_refl _) hc (Nat.one_dvd _) (hf.1 1 (by decide))

end A211384Rounding
#print axioms A211384Rounding.Peak.share_earlier
