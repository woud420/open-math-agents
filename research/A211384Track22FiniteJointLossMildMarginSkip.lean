import A211384Track22FiniteJointLossMildMarginProduct

/-!
# Missing either small deletion requires at least three large primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_margin_skip (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) (hq : 41≤q)
    (he : a (q*(z/5))≤1458*a d) (ht : d<q*(z/5))
    (hl : 5*((q*(z/5))/5)<d) (hu : q*(z/5)≤d+3) (ha : a d=modulus d)
    (hn : ¬6∣d) : 3≤(jointMarginSet d).card := by
  have hm : q≤47 := by
    have hm := h.joint_cap_six hz hs hf hh hd ho hc h₅
    unfold JointCapSix at hm;omega
  by_contra! hf'
  have hj := (h.joint_margin_both hz hs hf hh hd ho hc h₅ hq he ht).1
  have h₁ := h.joint_fold_support hz hs hf hh ho hc h₅
  have hk := Nat.pow_le_pow_right (joint_margin_pos hz) (by omega : (jointMarginSet d).card≤2)
  have hi : 2≤d := by
    have hh := Nat.mul_le_mul_right (z/5) hq
    clear * - hh hu hz;omega
  have hc' {i : Nat} (hg : 0< i) (hi : i≤d/2)
      (hp : ∀ x,d=2*x ∨ d=3*x→a x∣a i) : False :=
    Nat.not_lt_of_ge (le_trans (joint_margin_bound h₁ hl ht hu hm ha (positive hg) hp)
      (Nat.mul_le_mul (term_mono hi) hk)) hj
  by_cases h : 2∣d
  · apply hc' (by omega : 0<d/2) (le_refl _)
    intro x hx
    rw [show d/2=x by clear * - hx h hn;omega]
  by_cases h' : 3∣d
  · apply hc' (by omega : 0<d/3) (by omega)
    intro x hx
    rw [show d/3=x by clear * - hx h;omega]
  exact hc' (by decide : 0<1) (by omega) (fun x hx => by clear * - hx h h';omega)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_margin_skip
