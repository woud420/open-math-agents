import A211384Track22RecoverSpan

/-!
# Any interval of length at least thirty-one grows by twice its length
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem triple_from_sixteen (hd : 16 ≤ d) : 3*d ≤ a d := by
  have ha : a 16 = 72 := by
    rw [←table_sound 16 (by decide) (by decide)]
    decide +kernel
  have hb : a 18 = 120 := by
    rw [←table_sound 18 (by decide) (by decide)]
    decide +kernel
  by_cases he : d < 18
  · have := term_mono hd
    omega
  by_cases hf : d < 32
  · have := term_mono (show 18 ≤ d by omega)
    omega
  have ht := block_floor (by decide : 0 < 16) (d/16)
  have hh := term_mono (show d/16*16 ≤ d by omega)
  rw [ha] at ht
  omega

theorem long_growth (hw : 31 ≤ w) (x : ℕ) : a x+2*w ≤ a (x+w) := by
  let d := (w+1)/2
  have hd : 16 ≤ d := by unfold d;omega
  have hv : w ≤ 2*d ∧ 2*d ≤ w+1 := by unfold d;omega
  have := interval_multiple_growth (by omega : 0 < d) hv.2 x
  have := triple_from_sixteen hd
  omega

theorem fees_at_most_two (n x w : ℕ) : accumulated (fee n) x w ≤ 2*w := by
  induction w with
  | zero => simp [accumulated]
  | succ w ih =>
    have ht : fee n (x+w+1) ≤ 2 := by unfold fee;split <;> omega
    unfold accumulated at *
    rw [sum_range_succ]
    omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.triple_from_sixteen
#print axioms A211384Rounding.LastFall.long_growth
#print axioms A211384Rounding.LastFall.fees_at_most_two
