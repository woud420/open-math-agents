import A211384Track22FiniteJointLossMildMarginMinimum

/-!
# At least six large prime divisors if both small primes are missing
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_margin_heavy {D Y V K : Nat}
    (h₁ : K*Y^2*V<52488*D) (h₂ : Y≤2*K) (h₃ : Y^2≤V) :
    Y^5<104976*D := by
  have h₀ := Nat.mul_le_mul h₂ h₃
  have h₄ := Nat.mul_le_mul_left (Y^2) h₀
  exact lt_of_le_of_lt (le_trans (le_of_eq (by ring)) h₄)
    (lt_of_le_of_lt (le_of_eq (by ring))
    (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h₁ (by decide : 0<2))
      (le_of_eq (by ring))))

theorem Peak.joint_margin_empty (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) (hq : 41≤q)
    (he : a (q*(z/5))≤1458*a d) (ht : d<q*(z/5))
    (hl : 5*((q*(z/5))/5)<d) (hu : q*(z/5)≤d+3) (ha : a d=modulus d)
    (h₂ : ¬2∣d) (h₃ : ¬3∣d) : 6≤(jointMarginSet d).card := by
  have hm : q≤47 := by
    have hm := h.joint_cap_six hz hs hf hh hd ho hc h₅
    unfold JointCapSix at hm;omega
  by_contra! hf'
  have h₁ := h.joint_fold_support hz hs hf hh ho hc h₅
  have hk := Nat.pow_le_pow_right (joint_margin_pos hz) (by omega : (jointMarginSet d).card≤5)
  have hx := h.modulus_square_high hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at hx
  have hb := joint_margin_bound h₁ hl ht hu hm ha (by decide : 0<1)
    (fun x hx=>by clear * - hx h₂ h₃;omega)
  rw [one_mul] at hb
  have hn := le_trans (slot_gcd h).1 (slot_gcd h).2
  have hf' := (h.joint_margin_low hz hs hf hh ho hc h₅).1
  have hh' := Nat.pow_le_pow_left hf' 5
  rw [Nat.mul_pow] at hh'
  have hhi := Nat.mul_le_mul (by decide : 104976≤32768^5) (le_trans hb hk)
  exact Nat.not_lt_of_ge (le_trans hhi hh')
    (joint_margin_heavy (h.joint_jump_binary hz hd h₅ hq he) (by omega)
      (le_trans hx.le (term_mono (by omega))))

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_margin_empty
