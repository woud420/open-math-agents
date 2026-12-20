import A211384Track22FiniteCofaceBackStack

/-!
# Four distinct primes in a forced reset at the five side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.back_force_four (h : Peak 5 5 (2*x)) (hz : 27≤2*x)
    (hs : (test 5 5 (2*x)).oneSided (a (2*x-1)+2))
    (hf : (test 5 5 (2*x)).fits (a (2*x-1)+2))
    (hh : a (2*x-1)<2*(slots 5 5 (2*x)+1))
    (hm : 2≤multiplier (5*x)) (hb : 56*faceTrim 5 (2*x) x≤G 5 2 x*a x) :
    x%3≠2 ∧ ∃ d, BackFive x d ∧ SmallFour d := by
  obtain ⟨hv,d,hw⟩ := h.back_choice hz hs hf hh hm hb
  refine ⟨hv,d,hw,?_⟩
  by_contra hg
  obtain ⟨hd,h₃,h₅,_,_,hr,hy,hl,ht⟩ := hw
  have hx := (h.high_slot (by omega) hs hf hh).1
  obtain ⟨he,ha,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have hc := h.equal_cube hz hs hf hh
  rw [←he] at hc
  have hk := (trim_price (by decide : 0<5) (by decide : 0<2) (by omega : 0<x) ha).mpr hb
  apply back_stack_absorb (by omega : 0<x)
    (h.back_ramp (by omega) ha hc hl (by omega)) (by omega : 14*K 5 (2*x)≤a d)
  obtain ⟨h₂,ht⟩ := ht.resolve_left hg
  rcases ht with ht|ht
  · obtain ⟨p,q,r,y,hp,hq,hr',hi,hj,hy',hu,rfl⟩ :=
      three_without_four (by omega) ht hg
    have hp' := hp.large
    have hh' := hu 2 twoPrime h₂
    have : p=2 := by omega
    subst p
    rw [hr]
    exact h.before.back_stack_three (by omega) hy' hq hr' hi hj hu (by omega) h₃ h₅
  obtain ⟨i,_,rfl,hq,_⟩ := h.before.back_two_left (by omega : 14≤x)
    (by omega) (h.back_equal hz hs hf hh).2 ht (by omega) (by omega) h₃ h₅ hy (by omega)
  exact back_stack_two (by omega) (by omega) (by omega) hq

theorem Peak.back_four_descent (h : Peak 5 5 (2*x)) (hz : 27≤2*x)
    (hs : (test 5 5 (2*x)).oneSided (a (2*x-1)+2))
    (hc : ¬Nat.Prime (2*x))
    (hh : a (2*x-1)<2*(slots 5 5 (2*x)+1))
    (hm : 2≤multiplier (5*x)) (hb : 56*faceTrim 5 (2*x) x≤G 5 2 x*a x)
    (hh' : x%3=2 ∨ ∀ d, (d+1=5*x ∨ (d+2=5*x ∧ 3∣x)) → ¬SmallFour d) :
    FailedComposite 5 5 (2*x) ∧ Earlier (5*5*(2*x)) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨he,d,hd,hw⟩ := h.back_force_four hz hs hf hh hm hb
  exact (hh'.resolve_left he) d hd.1 hw

end A211384Rounding
#print axioms A211384Rounding.Peak.back_force_four
#print axioms A211384Rounding.Peak.back_four_descent
