import A211384Track22FiniteTieCutResult

/-!
# Failure of the independent polynomial conditions forces descent
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_independent_uniform (k : Nat) :
    ∃ w, ∀ n x q, Prior n → w≤x → x≤n → 1<q → ¬IsPrime x →
      a (2*x)=modulus (2*x) → a (x-1)<3*(slots 2 q x+1) →
      TieIndependent x q k := by
  obtain ⟨w,hw⟩ := tie_scale_uniform (k+k)
  refine ⟨w+1,?_⟩
  intro n x q h hx hn hq hc hm hu
  have ht := tie_share_slots (by decide : 1<2) hq (by omega : 0<x)
  exact h.tie_independent (hw _ _ h (by omega) hn) hq hc hm (by omega)

theorem tie_independent_descent (k : Nat) :
    ∃ w, ∀ q x, Peak 2 q x → w≤x → ¬Nat.Prime x →
      (test 2 q x).oneSided (a (x-1)+2) →
      a (x-1)<3*(slots 2 q x+1) → ¬TieIndependent x q k →
      FailedComposite 2 q x ∧ Earlier (2*q*x) := by
  obtain ⟨w,hw⟩ := tie_independent_uniform k
  refine ⟨w+26,?_⟩
  intro q x h hx hc hs hh he
  have hq := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left x (by omega : 0<2*q)
  exact h.test_descent (by omega) hc (fun hf=>he (hw _ _ _ h.before (by omega) hn
    hq (fun ht=>hc (prime_iff.mp ht)) (h.step_resets (by omega) (by omega) hs hf).2.1 hh))

end A211384Rounding
#print axioms A211384Rounding.tie_independent_uniform
#print axioms A211384Rounding.tie_independent_descent
