import A211384Track22FiniteCofaceBackEvenSix

/-!
# Descend unless a five-side reset has at least six primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.back_six (h : Peak 5 5 (2*x)) (hz : 27≤2*x)
    (hs : (test 5 5 (2*x)).oneSided (a (2*x-1)+2))
    (hf : (test 5 5 (2*x)).fits (a (2*x-1)+2))
    (hh : a (2*x-1)<2*(slots 5 5 (2*x)+1))
    (hm : 2≤multiplier (5*x)) (hb : 56*faceTrim 5 (2*x) x≤G 5 2 x*a x) :
    x%3≠2 ∧ ∃ d, BackFive x d ∧ 6≤d.primeFactors.card ∧
      a (2*x-1)^5<5184*a d := by
  obtain ⟨hv,d,hw,hu⟩ := h.back_force_four hz hs hf hh hm hb
  have hd := hw.1
  have hx := (h.high_slot (by omega) hs hf hh).1
  have hr : 5184≤a (Nat.sqrt d) := by
    have hi : 72≤Nat.sqrt d := Nat.le_sqrt.mpr (by omega)
    have hh' := h.before.small_square (by decide : 58≤72) (by omega)
    exact le_trans hh' (term_mono hi)
  have he := (h.step_resets (by omega) (by omega) hs hf).1
  have hc := h.equal_cube hz hs hf hh
  rw [←he] at hc
  have hi := h.reflect_five (by omega) (by decide) (by decide) hc
  have hl := hw.2.2.2.2.2.2.2.1
  have ha : a (2*x-1)^5<5184*a d := by omega
  have hm' := hw.2.2.2.2.2.1
  refine ⟨hv,d,hw,?_,ha⟩
  by_cases ho : 2∣d
  · obtain ⟨y,rfl⟩ := ho
    exact h.before.reflect_six (by omega : 2*x≤5*5*(2*x)) (by omega)
      hw.2.1 hw.2.2.1 (by omega) hu (by omega)
      (h.reflect_half_pay (by omega) (by omega) hc hl hm' (by omega))
  exact back_odd_six (by omega) hu hm' (by omega) ho hr ha

theorem Peak.back_six_descent (h : Peak 5 5 (2*x)) (hz : 27≤2*x)
    (hs : (test 5 5 (2*x)).oneSided (a (2*x-1)+2))
    (hc : ¬Nat.Prime (2*x))
    (hh : a (2*x-1)<2*(slots 5 5 (2*x)+1))
    (hm : 2≤multiplier (5*x)) (hb : 56*faceTrim 5 (2*x) x≤G 5 2 x*a x)
    (he : x%3=2 ∨ ∀ d, (d+1=5*x ∨ (d+2=5*x ∧ 3∣x)) → d.primeFactors.card≤5) :
    FailedComposite 5 5 (2*x) ∧ Earlier (5*5*(2*x)) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨hv,d,hw,hu,_⟩ := h.back_six hz hs hf hh hm hb
  have := (he.resolve_left hv) d hw.1
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.back_six
#print axioms A211384Rounding.Peak.back_six_descent
