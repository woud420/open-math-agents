import A211384Track22FiniteReturnGreedyCap

/-!
# A descent criterion using each exact greedy transition
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def returnGreedyBack (f : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, k => k
  | w+1, j, k => returnGreedyBack f w (j-1) (returnGreedyCap f j k)

theorem return_greedy_back_le {f : Nat → Nat} (w j k : Nat) :
    returnGreedyBack f w j k≤returnPitchBack f w j k := by
  induction w generalizing j k with
  | zero => exact Nat.le_refl _
  | succ w ih =>
    rw [returnGreedyBack,returnPitchBack]
    exact Nat.le_trans (ih _ _) (return_pitch_back_mono
      (Nat.le_trans (Nat.findGreatest_le _) (min_le_left ..)) _ _)

theorem return_greedy_bound {f : Nat → Nat} (hj : w+3≤j)
    (hf : ∀ d, 1≤d → d≤j → f d=a d)
    (hs : ∀ i, j-w≤ i → i<j → Q 2 i≤Q 2 (i+1))
    (hk : Q 2 j≤k) :
    Q 2 (j-w)≤returnGreedyBack f w j k := by
  induction w generalizing j k with
  | zero => exact hk
  | succ w ih =>
    rw [returnGreedyBack,show j-(w+1)=j-1-w by omega]
    have hu : Q 2 (j-1)≤Q 2 j := by
      simpa [Nat.sub_add_cancel (show 1≤j by omega)] using hs (j-1) (by omega) (by omega)
    exact ih (by omega) (fun d hd hl=>hf d hd (by omega))
      (fun i hi hl=>hs i (by omega) (by omega))
      (return_greedy_cap (by omega) hf hu hk)

theorem Peak.return_greedy_band (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^161≤q^41)
    {f : Nat → Nat} (hp : ∀ d, 1≤d → d<q*z → f d=a d) :
    Q 2 z*tieGap q z≤returnGreedyBack f (q-1) (q*z-1) (packCeiling z) := by
  have hv := h.pair.right.large
  have hh := Nat.mul_le_mul_left q hz
  have hx : q*z-1-(q-1)=q*(z-1) := by rw [Nat.mul_sub,Nat.mul_one];omega
  obtain ⟨ho,_,hl,_⟩ := h.return_tie_band hz hb hs hf he hq
  have ht := (h.return_trace_edge hz hb hs hf ho (dvd_refl (z-1))).1
  have hu := Nat.le_trans hl ht
  rw [←hx] at hu
  apply Nat.le_trans hu
  apply return_greedy_bound (by omega) (fun d h₁ h₂=>hp _ h₁ (by omega))
  · intro i h₁ h₂
    exact h.return_slope_order hz hb hs hf he (by omega) (by omega) (by omega)
  exact h.pack_fan_le hz hb hs hf (by omega) (by decide : ¬2∣1) (by omega) (by omega)

theorem Peak.return_greedy_band_descent (h : Peak 2 q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^161≤q^41)
    {f : Nat → Nat} (hp : ∀ d, 1≤d → d<q*z → f d=a d)
    (hl : returnGreedyBack f (q-1) (q*z-1) (packCeiling z)<Q 2 z*tieGap q z) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent hz hc
  intro hf
  exact Nat.not_le_of_gt hl (h.return_greedy_band hz (by omega) hs hf he hq hp)

end A211384Rounding
#print axioms A211384Rounding.return_greedy_back_le
#print axioms A211384Rounding.return_greedy_bound
#print axioms A211384Rounding.Peak.return_greedy_band
#print axioms A211384Rounding.Peak.return_greedy_band_descent
