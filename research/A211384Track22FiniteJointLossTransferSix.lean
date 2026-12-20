import A211384Track22FiniteJointLossMixedGains

/-!
# Every pair of complementary prime deletions carries the normalized common increase
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointSixAll (p q z i j t n : Nat) :=
  ∀ r∈(z/i).primeFactors, ∀ s∈(z/j).primeFactors, ∃ w, z=r*(s*w) ∧
    1<w ∧ r≠s ∧ r≠p ∧ s≠q ∧ i∣s*w ∧ j∣r*w ∧ t^n∣jointSix p q r s w

theorem Peak.joint_transfer_six (h : Peak p q z) (hs₀ : SmallFour z)
    (hi : CornerIndex z i) (hj : CornerIndex z j) (hl : Nat.lcm i j=z)
    (hn : ¬p∣z/i) (hm : ¬q∣z/j)
    (ht : IsPrime t) (he : ¬OriginRise p q z (t^(k+1)))
    (hd : t^(n+2*k)∣cornerRaw p q z i j) :
    JointSixAll p q z i j t n := by
  intro r hr s hs
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz := Nat.zero_lt_of_lt h.base
  obtain ⟨hr,h₁,_⟩ := Nat.mem_primeFactors.mp hr
  obtain ⟨hs,h₂,_⟩ := Nat.mem_primeFactors.mp hs
  have hr' := prime_iff.mpr hr
  have hs' := prime_iff.mpr hs
  have hu := (hi.sep hj hl).2.2
  have h₃ := Nat.dvd_trans (Nat.mul_dvd_mul_right h₁ i)
    (show z/i*i∣z by rw [hi.complement.2.2])
  have h₄ := Nat.dvd_trans (Nat.mul_dvd_mul_right h₂ j)
    (show z/j*j∣z by rw [hj.complement.2.2])
  have hv := Nat.Coprime.of_dvd_left h₁ (Nat.Coprime.of_dvd_right h₂ hu)
  obtain ⟨w,hw⟩ := hv.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_trans h₁ hi.complement.2.1) (Nat.dvd_trans h₂ hj.complement.2.1)
  rw [Nat.mul_assoc] at hw
  have hi' : i∣s*w := Nat.dvd_of_mul_dvd_mul_left hr.pos (by rwa [←hw])
  have hj' : j∣r*w := Nat.dvd_of_mul_dvd_mul_left hs.pos
    (by rw [Nat.mul_left_comm,←hw];exact h₄)
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*(s*w))
  have hw₀ := Nat.pos_of_mul_pos_left hx
  have hy := Nat.mul_pos hr.pos hw₀
  have hw' := prime_complement hs' (small_four_not_prime hr' hx (hw ▸ hs₀)).2
    (small_four_not_prime hr' hx (hw ▸ hs₀)).1
  have h₅ : r≠p := fun e=>hn (e ▸ h₁)
  have h₆ : s≠q := fun e=>hm (e ▸ h₂)
  have h₇ : r≠s := by
    rintro rfl
    have he := hv.gcd_eq_one
    rw [Nat.gcd_self] at he
    exact hr.ne_one he
  refine ⟨w,hw,hw',h₇,h₅,h₆,hi',hj',?_⟩
  have h₈ := h.joint_gain_absent hr' hs' hw' hw h₅ h₆ ht (Nat.succ_pos k) he
  have h₉ := joint_five_pos hp hq hr.pos hs.pos hw₀
  have h₁₀ := joint_six_pos (q:=q) (r:=r) hp hs.pos hw₀
  have h₁₁ := corner_restrict
    (Nat.mul_pos (positive (Nat.mul_pos hp hi.1)) (positive (Nat.mul_pos hq hj.1)))
    (Nat.mul_pos (positive (Nat.mul_pos hp hx)) (positive (Nat.mul_pos hq hy)))
    (Nat.mul_dvd_mul (divides (Nat.mul_dvd_mul_left p hi'))
      (divides (Nat.mul_dvd_mul_left q hj'))) (Nat.dvd_refl (a z*modulus (p*q*z)))
  change cornerRaw p q z i j∣cornerRaw p q z (s*w) (r*w) at h₁₁
  have h₁₂ := Nat.dvd_trans hd h₁₁
  rw [hw] at h₁₂
  have h₁₃ := Nat.dvd_trans h₁₂ (joint_gain_six hp hq hr'.large hs'.large hw₀)
  rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization h₉.ne'] at h₈
  rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization (Nat.mul_pos h₁₀ (Nat.pow_pos h₉)).ne',
    joint_value_mul h₁₀ (Nat.pow_pos h₉),joint_value_pow] at h₁₃
  exact ((prime_iff.mp ht).pow_dvd_iff_le_factorization h₁₀.ne').mpr (by omega)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_transfer_six
