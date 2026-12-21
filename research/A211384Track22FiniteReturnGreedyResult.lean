import A211384Track22FiniteReturnGreedyPath

/-!
# Descent from a bounded set of initial quotient candidates
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_greedy_descent (h : Peak 2 q z)
    (hz : 26≤z) (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) {f : Nat → Nat}
    (hp : ∀ d, 1≤d → d<q*z → f d=a d)
    (hl : ∀ u, ¬ReturnGreedyPath f q z u) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent hz hc
  intro hf
  exact hl _ (h.return_greedy_path hz (by omega) hs hf he hp)

theorem Peak.return_greedy_short (h : Peak 2 q z)
    (hz : 26≤z) (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^161≤q^41)
    {f : Nat → Nat} (hp : ∀ d, 1≤d → d<q*z → f d=a d)
    (hl : ∀ u, Q 2 z*tieGap q z≤u →
      u≤returnGreedyBack f (q-1) (q*z-1) (packCeiling z) →
      ¬ReturnGreedyPath f q z u) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent hz hc
  intro hf
  have hb : 0<a (z-1)+2 := by omega
  have hv := h.pair.right.large
  have hh := Nat.mul_le_mul_left q hz
  have hx : q*z-1-(q-1)=q*(z-1) := by rw [Nat.mul_sub,Nat.mul_one];omega
  obtain ⟨ho,_,hu,_⟩ := h.return_tie_band hz hb hs hf he hq
  have ht := (h.return_trace_edge hz hb hs hf ho (dvd_refl (z-1))).1
  apply hl _ (Nat.le_trans hu ht) _ (h.return_greedy_path hz hb hs hf he hp)
  rw [←hx]
  apply return_greedy_bound (by omega) (fun d h₁ h₂=>hp _ h₁ (by omega))
  · intro i h₁ h₂
    exact h.return_slope_order hz hb hs hf he (by omega) (by omega) (by omega)
  exact h.pack_fan_le hz hb hs hf (by omega) (by decide : ¬2∣1) (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.Peak.return_greedy_descent
#print axioms A211384Rounding.Peak.return_greedy_short
