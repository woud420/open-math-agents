import A211384Track22FiniteTieLiftResult

/-!
# Uniform binary descent with a growing lower bound for every independent cost
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_raised_descent (b k : Nat) (hb : 0<b) (ho : ¬2∣b) :
    ∃ w, ∀ q x m, Peak 2 q x → w≤x → 1<m → m^12≤x → ¬Nat.Prime x →
      (test 2 q x).oneSided (a (x-1)+2) →
      a (x-1)<3*(slots 2 q x+1) → ¬TieRaised x q k (Q b m) →
      FailedComposite 2 q x ∧ Earlier (2*q*x) := by
  obtain ⟨w,hw⟩ := tie_raised_uniform b k hb ho
  refine ⟨w+26,?_⟩
  intro q x m h hx hm hm' hc hs hh he
  have hq := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left x (by omega : 0<2*q)
  exact h.test_descent (by omega) hc (fun hf=>he (hw _ _ _ _ h.before (by omega) hn hm hm'
    hq (fun ht=>hc (prime_iff.mp ht)) (h.step_resets (by omega) (by omega) hs hf).2.1 hh))

theorem tie_raised_growth (k t : Nat) :
    ∃ w, ∀ q x, Peak 2 q x → w≤x →
      (test 2 q x).oneSided (a (x-1)+2) →
      (test 2 q x).fits (a (x-1)+2) →
      a (x-1)<3*(slots 2 q x+1) →
      ∃ m, 1<m ∧ m^12≤x ∧ x≤(2*m)^12 ∧ t<Q 3 m ∧ TieRaised x q k (Q 3 m) := by
  obtain ⟨u,hu⟩ := tie_raised_uniform 3 k (by decide) (by decide)
  obtain ⟨v,hv⟩ := uniform_quotients t
  refine ⟨u+(2*(v+2))^12+26,?_⟩
  intro q x h hx hs hf hh
  have hq := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left x (by omega : 0<2*q)
  obtain ⟨m,hm,hm',he⟩ := tie_lift_interval (by omega : 0<x)
  have ht : v+2<m := by
    by_contra! hw
    have := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hw) 12
    omega
  have hc : ¬IsPrime x := by
    intro hp
    have := h.step_strict (by omega) (by omega) hs hf
    rw [prime_step hp (by omega)] at this
    have := positive (by omega : 0<x-1)
    omega
  have hl := Nat.le_self_pow (by decide : (12:Nat)≠0) m
  have h₁ := Nat.mul_le_mul_right x (by omega : 4≤2*q)
  exact ⟨m,by omega,hm',he,hv _ _ _ h.before (by decide) (by omega) (by omega),
    hu _ _ _ _ h.before (by omega) hn (by omega) hm' hq hc
      (h.step_resets (by omega) (by omega) hs hf).2.1 hh⟩

end A211384Rounding
#print axioms A211384Rounding.tie_raised_descent
#print axioms A211384Rounding.tie_raised_growth
