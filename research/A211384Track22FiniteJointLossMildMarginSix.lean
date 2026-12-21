import A211384Track22FiniteJointLossMildMarginSkip

/-!
# Both small deletions share the sixth part of the jump index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_margin_lcm (hx : 0<x) :
    ∃ B, 0<B ∧ B*a x=a (3*x)*a (2*x) ∧
      ∀ y, 6*x=2*y ∨ 6*x=3*y→a y∣B := by
  refine ⟨Q 2 x*a (3*x),Nat.mul_pos (q_pos (by decide) hx)
    (positive (Nat.mul_pos (by decide) hx)),?_,?_⟩
  · rw [Nat.mul_comm (Q 2 x),Nat.mul_assoc,quot]
  intro y hy
  rcases hy with h|h
  · rw [show y=3*x by omega]
    exact Nat.dvd_mul_left ..
  rw [show y=2*x by omega,←quot 2]
  exact Nat.mul_dvd_mul_left _ (divides (Nat.dvd_mul_left ..))

theorem Peak.joint_margin_six (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) (hq : 41≤q)
    (he : a (q*(z/5))≤1458*a d) (ht : d<q*(z/5))
    (hl : 5*((q*(z/5))/5)<d) (hu : q*(z/5)≤d+3) (ha : a d=modulus d)
    (hn : 6∣d) (hq' : q≤43) : 2≤(jointMarginSet d).card := by
  by_contra! hc'
  have hj := (h.joint_margin_both hz hs hf hh hd ho hc h₅ hq he ht).2
  have h₁ := h.joint_fold_support hz hs hf hh ho hc h₅
  have hk := Nat.pow_le_pow_right (joint_margin_pos hz) (by omega : (jointMarginSet d).card≤1)
  rw [pow_one] at hk
  have hv := Nat.mul_le_mul_right (z/5) hq'
  have hv' := Nat.mul_le_mul_right (z/5) hq
  obtain ⟨x,rfl⟩ := hn
  have h₅' := Nat.mul_div_cancel' h₅
  have hx : z≤x := by clear * - hu h₅' hv' hz;omega
  have hy : 2*x≤3*(z-1) := by clear * - ht h₅' hv hz;omega
  obtain ⟨B,hb,he',hp⟩ := joint_margin_lcm (by omega : 0<x)
  have hh' := joint_margin_bound h₁ hl ht hu (by omega) ha hb hp
  have h₂ := le_trans hh' (Nat.mul_le_mul_left _ hk)
  have h₃ := Nat.mul_le_mul h₂ (term_mono hx)
  rw [Nat.mul_right_comm,he'] at h₃
  rw [show 6*x/2=3*x by omega] at hj
  exact Nat.not_lt_of_ge (le_trans h₃ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (term_mono hy)))) hj

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_margin_six
