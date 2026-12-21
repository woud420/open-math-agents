import A211384Track22FiniteJointLossMildGapWide

/-!
# At least two distinct prime divisors must precede q
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_mild_gap_single (h : Peak 2 q (p*x)) (hz : 27≤p*x)
    (hs : (test 2 q (p*x)).oneSided (a (p*x-1)+2)) (hf : (test 2 q (p*x)).fits (a (p*x-1)+2))
    (hh : a (p*x-1)<2*(slots 2 q (p*x)+1))
    (hd : Q 2 (p*x)*a (p*x-1)<6*Q 2 (p*x-1))
    (o : JointOrbit (p*x) p r s t u v) (hp : p<q) (hq : 11≤q) (hr : q≤r) : False := by
  by_cases hh' : 2*p<q
  · exact h.joint_mild_gap_wide hz hs hf hh hd o hh' hr
  have h₀ := (h.high_slot (by omega) hs hf hh).1
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<p*x)
  have h₁ := Nat.mul_le_mul_right x (show q≤2*p by omega)
  rw [Nat.mul_assoc] at h₁
  have h₂ := Nat.mul_le_mul_right x hp.le
  apply Nat.not_lt_of_ge (h.joint_mild11_keep hz hs hf hh o hp hr)
  exact h.joint_mild11_shift hz hs hf hh hd (by decide : 0<5) (by decide)
    (by omega) (by decide : 0<2) (by decide : 0<3) (by decide)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem Peak.joint_mild_gap_next (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) :
    ∃ p r s t u v,JointOrbit z p r s t u v ∧ r<q ∧ 13≤q := by
  have hq := h.pair.right.large
  have h₀ := h.pair.odd
  have h₁ : 13≤q := by
    by_cases h₁ : q=3
    · subst q
      exact False.elim (h.joint_mild_three hz hs hf hh hd ho hc)
    by_cases h₄ : q=4
    · have h₅ := (prime_iff.mp h.pair.right)
      rw [h₄] at h₅
      exact False.elim ((by decide : ¬Nat.Prime 4) h₅)
    have h₂ := joint_orbit_primes h.pair.right (by omega)
    by_cases h₃ : q=5
    · subst q
      exact False.elim (h.joint_mild5 hz hs hf hh hd ho hc)
    by_cases h₃ : q=7
    · subst q
      exact False.elim (h.joint_mild7 hz hs hf hh hd ho hc)
    by_cases h₃ : q=11
    · subst q
      exact False.elim (h.joint_mild11 hz hs hf hh hd ho hc)
    omega
  obtain ⟨p,r,s,t,u,v,o⟩ := h.joint_orbit hz hs hf hh ho hc
  refine ⟨p,r,s,t,u,v,o,?_,h₁⟩
  by_contra! hr
  by_cases hp : p<q
  · obtain ⟨x,hx⟩ := (joint_orbit_factor o.fp).dvd
    subst z
    exact h.joint_mild_gap_single hz hs hf hh hd o hp (by omega) hr
  have h₀ := joint_tern_lower (h.span_double_six (by omega) ho hs hf hh) (by omega)
  apply h.joint_mild7_plain hz hs hf hh hd (by omega) (by omega)
  intro i hi
  rw [o.hset] at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  have hs := o.hs
  have ht := o.ht
  have hu := o.hu
  have hv := o.hv
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_mild_gap_next
