import A211384Track22OffsetLMersenneBound
import A211384Track22FiniteGrowth

/-!
# Unconditional restrictions on every low index and the predecessors in a binary peak
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem finite_mersenne (b : Nat) :
    ∃ w, ∀ n k, Prior n → 2*(2^k-1)<n → Q 2 (2^k-1)≤b → k<w := by
  rcases above_or_bounded with hg|⟨t,ht⟩
  · obtain ⟨u,hu⟩ := hg.mersenne_bound b
    refine ⟨u+2,?_⟩
    intro n k h hn hc
    by_cases hk : 2≤k
    · have hi := Nat.lt_two_pow_self (n:=k)
      have hd := Nat.pow_dvd_pow 2 (by omega : 1≤k)
      rw [Nat.pow_one] at hd
      have := hu n k ⟨h,⟨by omega,hn,hc⟩,by omega⟩
      omega
    omega
  refine ⟨t+2,?_⟩
  intro n k h hn _
  have := ht n h
  have := Nat.lt_two_pow_self (n:=k)
  omega

theorem finite_two_power (b : Nat) :
    ∃ w, ∀ n x k, Prior n → 0<x → 2*x<n → Q 2 x≤b → 2^k∣x → k<w := by
  rcases above_or_bounded with hg|⟨t,ht⟩
  · exact hg.two_power_bound b
  refine ⟨t+1,?_⟩
  intro n x k h hx hn _ hd
  have := ht n h
  have := Nat.le_of_dvd hx hd
  have := Nat.lt_two_pow_self (n:=k)
  omega

theorem finite_two_binary (b : Nat) :
    ∃ w, ∀ q z k, Peak 2 q z → ¬2∣z → Q 2 z≤b →
      (2^k∣q-1 ∨ (b*modulus (q*z)<a (q*z) ∧ 2^k∣q*z-1)) → k<w := by
  obtain ⟨w,hw⟩ := finite_two_power b
  rcases above_or_bounded with hg|⟨t,ht⟩
  · obtain ⟨u,hu⟩ := hg.low_previous b
    refine ⟨u+w,?_⟩
    intro q z k h ho hb hd
    have hz := h.base
    have hq := h.pair.right.large
    have hn := lt_index hz (by omega : 0<q)
    rw [Nat.mul_comm z] at hn
    have hi : Prior (2*(q*z)) := by rw [←Nat.mul_assoc];exact h.before
    rcases hd with hd|⟨ha,hd⟩
    · by_cases hh : u≤q
      · have hc := h.joint_all ho hb q hq (Nat.dvd_mul_right ..)
        have he := hu _ q hi hh (by omega) hc (no_three_prime h.pair.right)
        have := hw _ _ _ hi (by omega) (by omega) he hd
        omega
      have := Nat.le_of_dvd (by omega : 0<q-1) hd
      have := Nat.lt_two_pow_self (n:=k)
      omega
    have hc : Q 2 (q*z-1)≤b := Nat.le_of_not_lt fun he =>
      Nat.not_le_of_lt ha (step_small (by omega) (Nat.le_trans (Nat.le_of_lt h.loss) hb) he)
    have := hw _ _ _ hi (by omega) (by omega) hc hd
    omega
  refine ⟨t+1,?_⟩
  intro q z k h _ _ hd
  have hz := h.base
  have hq := h.pair.right.large
  have hn := lt_index hz (by omega : 0<q)
  rw [Nat.mul_comm z] at hn
  have hi := ht _ h.before
  rw [Nat.mul_assoc] at hi
  have := Nat.lt_two_pow_self (n:=k)
  rcases hd with hd|⟨_,hd⟩
  · have := Nat.le_of_dvd (by omega : 0<q-1) hd;omega
  have := Nat.le_of_dvd (by omega : 0<q*z-1) hd;omega

end A211384Rounding
#print axioms A211384Rounding.finite_mersenne
#print axioms A211384Rounding.finite_two_power
#print axioms A211384Rounding.finite_two_binary
