import A211384Track22FiniteReturnCommonCross

/-!
# Two opposite contributions at multipliers two and three force the deletions three, five and seven
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem ReturnCommon.ternary (htt : ReturnCommon 2 3 z b 3 5 u v)
    (h : Peak 2 3 z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 3 z).oneSided (a (z-1)+2)) (hf : (test 2 3 z).fits (a (z-1)+2))
    (hy : a (z-1)<6*b) :
    (u=5 ∧ v=7) ∨ (u=7 ∧ v=5) := by
  have ⟨_,_,hu,hv,_,_,hu',hv',_⟩ := htt
  have hf' := (h.symm.crossing (by omega)).reset
    (h.step_resets (by omega) (by omega) hs hf).2.2
    (h.step_resets (by omega) (by omega) hs hf).2.1 (by omega : 0<a (z-1)+2)
  have hm := htt.symm.compact h.symm hz hc (oneSided_swap hs) hf' hy
  have hu₀ := Nat.mem_primeFactors.mp hu
  have hv₀ := Nat.mem_primeFactors.mp hv
  have hu₁ := prime_iff.mpr hu₀.1
  have hv₁ := prime_iff.mpr hv₀.1
  have h₀ : (u=5 ∧ (v=7 ∨ v=11 ∨ v=13)) ∨ (v=5 ∧ (u=7 ∨ u=11 ∨ u=13)) := by
    rcases lt_or_gt_of_ne hm.1 with h₁|h₁
    · exact .inl (return_edge_three hu₁ hv₁ hu' h₁ hm.2)
    exact .inr (return_edge_three hv₁ hu₁ hv' h₁ (fun h=>hm.2 h.symm))
  have hv₂ := (htt.slice h hz hc hs hf hy).2.1
  have hu₂ := (htt.exch.slice h hz hc hs hf hy).1
  have hu₃ := Nat.mul_div_cancel' hu₀.2.1
  have hv₃ := Nat.mul_div_cancel' hv₀.2.1
  have ⟨ha,hb,_⟩ := htt
  have ha₀ := Nat.mul_div_cancel' (Nat.mem_primeFactors.mp ha).2.1
  have hb₀ := Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hb).2.1
  by_cases hm' : u≤7
  · rcases h₀ with h₁|h₁
    · obtain ⟨_,h₁⟩ := h₁
      rcases h₁ with rfl|rfl|rfl <;> omega
    omega
  have hu₄ := Nat.mul_le_mul_right (z/u) (by omega : 11≤u)
  -- The product comparison uses i=max(⌈2(z/5)/3⌉,⌈3(z/u)/2⌉).
  let i := max ((2*(z/5)+2)/3) ((3*(z/u)+1)/2)
  have hi : 2*(z/5)≤3*i ∧ 3*(z/u)≤2*i ∧ i≤z/5 ∧ 2*(3*i)≤z-1 ∧ 1< i := by
    unfold i
    have ht : 1140≤z := return_initial (by omega) (h.step_strict (by omega) (by omega) hs hf)
    omega
  have hw := h.before.product (by decide : 0<3) (by decide : 0<2) hi.2.2.2.2
    (.inl (by decide)) (by omega)
  have hg := Nat.le_trans (Nat.mul_le_mul (term_mono hi.1) (term_mono hi.2.1))
    (le_trans hw (Nat.mul_le_mul (term_mono (by omega : 3*(2*i)≤z-1)) (term_mono hi.2.2.1)))
  have hh := h.return_six_cut hz hc hs hf hu
  exact False.elim (Nat.not_lt_of_ge (le_trans (Nat.mul_le_mul hh hg)
    (le_of_eq (by ac_rfl))) hu₂)

end A211384Rounding
#print axioms A211384Rounding.ReturnCommon.ternary
