import A211384Track22FiniteJointLossOrbitExponents

/-!
# A single exponent threshold works for all odd six-prime supports
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_orbit_uniform_bound (b : Nat) :
    ∃ m, 0<m ∧ ∀ q z p r, m≤q → ¬2∣z →
      IsPrime p → IsPrime r → p<b → r<b → p≠r → p^m∣z → r^m∣z → JointOrbitCycle q z := by
  classical
  let e := ((Finset.range b) ×ˢ (Finset.range b)).filter
    (fun a=>IsPrime a.1 ∧ IsPrime a.2 ∧ a.1≠a.2)
  have h₁ : ∀ t : Nat×Nat, ∃ i, t∈e → ∀ q z, i≤q → ¬2∣z →
      t.1^i∣z → t.2^i∣z → JointOrbitCycle q z := by
    intro t
    by_cases he : t∈e
    · obtain ⟨hp,hr,hn⟩ := (Finset.mem_filter.mp he).2
      obtain ⟨m,hm⟩ := joint_orbit_two_exponents hp hr hn
      exact ⟨m,fun _=>hm⟩
    exact ⟨1,fun ht=>False.elim (he ht)⟩
  choose f hf using h₁
  let m := e.sup f+1
  refine ⟨m,by unfold m;omega,?_⟩
  intro q z p r hq ho hp hr hp' hr' hn h₃ h₄
  have he : (p,r)∈e := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hp', Finset.mem_range.mpr hr'⟩,hp,hr,hn⟩
  have h₂ := le_trans (Finset.le_sup (f:=f) he) (Nat.le_succ _)
  exact hf (p,r) he q z (le_trans h₂ hq) ho (dvd_trans (pow_dvd_pow p h₂) h₃)
    (dvd_trans (pow_dvd_pow r h₂) h₄)

theorem joint_orbit_uniform :
    ∃ m, 0<m ∧ ∀ q z p r, m≤q → ¬2∣z →
      IsPrime p → IsPrime r → p≠r → p^m∣z → r^m∣z →
      Peak 2 q z → 27≤z → (test 2 q z).oneSided (a (z-1)+2) →
      (test 2 q z).fits (a (z-1)+2) → a (z-1)<2*(slots 2 q z+1) →
      7≤z.primeFactors.card := by
  obtain ⟨m,hm,h₀⟩ := joint_orbit_uniform_bound 63504
  refine ⟨m,hm,?_⟩
  intro q z p r hq ho hp hr hn hd he h hz hs hf hh
  by_contra! hl
  have hb := h.joint_orbit_finite hz hs hf hh ho (by omega)
  have h₁ := hb.small (Nat.mem_primeFactors.mpr
    ⟨prime_iff.mp hp,dvd_trans (dvd_pow_self _ hm.ne') hd,by omega⟩)
  have h₂ := hb.small (Nat.mem_primeFactors.mpr
    ⟨prime_iff.mp hr,dvd_trans (dvd_pow_self _ hm.ne') he,by omega⟩)
  exact h.joint_orbit_forbid hz hs hf hh ho (by omega) (h₀ q z p r hq ho hp hr h₁ h₂ hn hd he)

end A211384Rounding
#print axioms A211384Rounding.joint_orbit_uniform_bound
#print axioms A211384Rounding.joint_orbit_uniform
