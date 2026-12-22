import A211384Track22ActualMirror
import A211384Track22ActualFlat

/-!
# A strict crossing with a two-sided bound on its modulus
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstSlow.ends (h : FirstSlow b c d i j) :
    weight b c j ≤ R b (j-1)^(j-d) ∧ R b j < R b (j-1) := by
  have hh := h.start
  have hl := h.late
  have ha := (compare_steps (by omega : d < j-1)
    (h.rising (j-1) (by omega) (by omega))).2
  rw [show j-1+1=j by omega] at ha
  refine ⟨ha,lt_of_not_ge fun he => ?_⟩
  exact h.slow.not_ge (ha.trans (Nat.pow_le_pow_left he _))

theorem FirstSlow.cross (h : FirstSlow b c d i j) (hb : IsPrime b) :
    ∃ t, b^(j-1) < t ∧ t < b^j ∧ Exit b (b^j) (R b j+1) t ∧
      a t ≤ R b j * modulus t ∧
      weight b c j ≤ R b j ^ 2 * (c*modulus t) := by
  have hd := h.shift
  have hi := h.start
  have hl := h.late
  have hp := h.base
  have h₀ := Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ j-1 by omega)
  rw [Nat.pow_one] at h₀
  have ht₀ := Nat.pow_lt_pow_right hp (show j-1 < j by omega)
  obtain ⟨t,ht,e⟩ := exists_exit (hp.trans_le h₀) ht₀.le
    (show R b j+1 ≤ Q b (b^(j-1)) from h.ends.2) (Nat.lt_succ_self _)
  have hs := e.upto
  have hg := e.low t le_rfl hs
  have hu : a t ≤ R b j * modulus t := by
    have hv := crossing_limit (by omega) (by omega) e.high hg
    obtain ⟨s,he⟩ := modulus_dvd (by omega : 3 ≤ t)
    rw [he,Nat.mul_comm] at hv
    rw [he,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (by have := Nat.lt_of_mul_lt_mul_right hv; omega)
  have hm : b^j ≤ b*t := by
    rw [←Nat.sub_add_cancel (by omega : 1 ≤ j),Nat.pow_succ']
    exact Nat.mul_le_mul_left _ ht.le
  have ha := (term_mono hm).trans ((quot b t).symm.le.trans
    (Nat.mul_le_mul (show Q b t ≤ R b j by omega) hu))
  rw [←Nat.mul_assoc,←Nat.pow_two] at ha
  refine ⟨t,ht,lt_of_le_of_ne hs ?_,e,hu,?_⟩
  · intro he
    have hx := e.high
    rw [he] at hx
    have hz := ratio_floor (by omega : 0 < b) (by omega : 3 ≤ b^j)
    have hy : a (b^j)/modulus (b^j) = R b (j-1) := by
      rw [←Nat.sub_add_cancel (by omega : 1 ≤ j),Nat.pow_succ',power_modulus hb,
        R,Q,Nat.add_sub_cancel]
    rw [hy] at hz
    exact (lt_min (show R b j < Q b (b^j-1) from hx) h.ends.2).not_ge hz
  rw [weight,Nat.mul_left_comm (R _ _ ^ 2)]
  exact Nat.mul_le_mul_left _ ha

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstSlow.ends
#print axioms A211384Rounding.LastFall.FirstSlow.cross
