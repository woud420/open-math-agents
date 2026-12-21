import A211384Track22FiniteJointLossMildMarginEmpty

/-!
# Four large primes at an odd jump below nine times the original index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_margin_odd (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) (hq : 41≤q)
    (he : a (q*(z/5))≤1458*a d) (ht : d<q*(z/5))
    (hl : 5*((q*(z/5))/5)<d) (hu : q*(z/5)≤d+3) (ha : a d=modulus d)
    (h₂ : ¬2∣d) (hq' : q≤43) : 4≤(jointMarginSet d).card := by
  by_cases h₃ : 3∣d
  · by_contra! hf'
    have h₁ := h.joint_fold_support hz hs hf hh ho hc h₅
    have hk := Nat.pow_le_pow_right (joint_margin_pos hz) (by omega : (jointMarginSet d).card≤3)
    have hv := Nat.mul_le_mul_right (z/5) hq'
    have hv' := Nat.mul_le_mul_right (z/5) hq
    have h₀ := (h.high_slot (by clear * - hz;omega) hs hf hh).1
    have h₅' := Nat.mul_div_cancel' h₅
    have hi : d/3≤3*(z-1) := by clear * - ht h₅' hv h₀;omega
    have hp : 0<d/3 := by clear * - hu h₅' hv' h₀;omega
    have hb := joint_margin_bound h₁ hl ht hu (by omega) ha (positive hp)
      (fun x hx=>by rw [show d/3=x by clear * - hx h₂;omega])
    have hh' := Nat.pow_le_pow_left (h.joint_margin_low hz hs hf hh ho hc h₅).1 3
    rw [Nat.mul_pow] at hh'
    have hm := le_trans hb (Nat.mul_le_mul (term_mono hi) hk)
    have hn := le_trans (slot_gcd h).1 (slot_gcd h).2
    have h₁ := Nat.mul_le_mul_left (a (z-1)^2) (by omega : a (z-1)≤2*Q 2 z)
    have h₄ : 52488*(2*a d)≤a (3*(z-1))*(a (z-1)^2*(2*Q 2 z)) := by
      have ha := Nat.mul_le_mul_left (a (3*(z-1))) (le_trans hh'
        (le_trans (le_of_eq (by ring)) h₁))
      have hb := Nat.mul_le_mul (by decide : 52488*2≤32768^3) hm
      exact le_trans (le_of_eq (by ring)) (le_trans hb (le_trans (le_of_eq (by ring)) ha))
    have h₅'' := Nat.mul_lt_mul_of_pos_left (h.joint_jump_binary hz hd h₅ hq he) (by decide : 0<2)
    exact Nat.not_lt_of_ge (le_trans (le_of_eq (by ring))
      (le_trans h₄ (le_of_eq (by ring)))) h₅''
  exact le_trans (by decide : 4≤6) (h.joint_margin_empty hz hs hf hh hd ho hc h₅ hq
    he ht hl hu ha h₂ h₃)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_margin_odd
