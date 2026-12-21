import A211384Track22FiniteReturnPitch

/-!
# Lower bounds on the number of rises from incompatible pitches
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ReturnPitchFit (q z i w : Nat) :=
  ∃ k, Q 2 (q*(z-1))≤k ∧ k≤packCeiling z ∧ returnPitch i w∣k

theorem Peak.return_pitch_cost (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hm : w*m<q)
    (hw : ∀ i, q*(z-1)≤ i → i+w<q*z → ¬ReturnPitchFit q z i w) :
    m≤returnTotal q z ∧
    2*(Q 2 (q*(z-1))+m)*a (z-1)<Q 2 z*a z := by
  have hx : q*(z-1)+w*m<q*z := by
    have := Nat.le_mul_of_pos_right q (by omega : 0<z)
    rw [Nat.mul_sub,Nat.mul_one];omega
  have hi (i : Nat) (hl : q*(z-1)≤ i) (hu : i+w≤q*z-1) :
      Q 2 i<Q 2 (i+w) := by
    have hh := h.return_slope_order hz hb hs hf he hl (Nat.le_add_right i w) (by omega)
    apply Nat.lt_of_le_of_ne hh
    intro hn
    obtain ⟨h₁,h₂,h₃⟩ := h.return_pitch hz hb hs hf he hl (by omega) hn
    exact hw i hl (by omega) ⟨_,h₂,h₃,h₁⟩
  have ht := return_blocks (m:=m) hi (by omega)
  have hu := h.return_slope_order hz hb hs hf he
    (Nat.le_add_right (q*(z-1)) (w*m)) (show q*(z-1)+w*m≤q*z-1 by omega) (by omega)
  obtain ⟨ha,hc⟩ := h.return_total hz hb hs hf he
  have hv : m≤returnTotal q z := by omega
  exact ⟨hv,Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hv _))) hc⟩

theorem Peak.return_pitch_descent (h : Peak 2 q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) (hm : w*m<q)
    (hw : ∀ i, q*(z-1)≤ i → i+w<q*z → ¬ReturnPitchFit q z i w)
    (ht : Q 2 z*a z≤2*(Q 2 (q*(z-1))+m)*a (z-1)) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent hz hc
  intro hf
  exact Nat.not_le_of_lt (h.return_pitch_cost hz (by omega) hs hf he hm hw).2 ht

end A211384Rounding
#print axioms A211384Rounding.Peak.return_pitch_cost
#print axioms A211384Rounding.Peak.return_pitch_descent
