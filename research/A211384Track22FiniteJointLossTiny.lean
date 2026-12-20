import A211384Track22FiniteJointLossOrigin
import A211384Track22FiniteSpanGridTau

/-!
# One common payment for fixed high powers of the first few primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointTinySet (z m v : Nat) :=
  z.primeFactors.filter (fun r=>r<2^v ∧ 2^m≤z.factorization r)
def jointTiny (p z m v : Nat) :=
  ∏ r∈jointTinySet z m v, Q p (z/spanLevel r m)

theorem joint_tiny_mem (hr : r∈jointTinySet z m v) :
    r∈z.primeFactors ∧ r<2^v ∧ m<spanLadder z r := by
  obtain ⟨hr,h₁,h₂⟩ := Finset.mem_filter.mp hr
  exact ⟨hr,h₁,Nat.lt_succ_of_le ((Nat.le_log2 (Nat.ne_of_gt
    (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) h₂))).mpr h₂)⟩

theorem joint_tiny_pos (hp : 0<p) (hz : 0<z) : 0<jointTiny p z m v := by
  apply Finset.prod_pos
  intro r hr
  obtain ⟨hr,_,hl⟩ := joint_tiny_mem hr
  have hv := span_level_dvd hr hl
  exact q_pos hp (Nat.div_pos (Nat.le_of_dvd hz hv) (Nat.pos_of_dvd_of_pos hv hz))

theorem Prior.joint_tiny (h : Prior n) (hp : IsPrime p) (hs : SmallFour (p*z))
    (hz : 1<z) (hn : z≤n) (ht : (2*p+1)^(8*2^v)≤2^(2^m)) :
    jointTiny p z m v^8≤a (z-1) := by
  have hw : (jointTinySet z m v).card≤2^v := by
    simpa only [Finset.card_range] using Finset.card_le_card
      (show jointTinySet z m v⊆Finset.range (2^v) from
        fun _ hr=>Finset.mem_range.mpr (joint_tiny_mem hr).2.1)
  have hh : jointTiny p z m v^(8*2^v)≤a (z-1)^(2^v) := by
    apply le_trans _ (Nat.pow_le_pow_right (positive (by omega)) hw)
    rw [jointTiny,←Finset.prod_pow,←Finset.prod_const]
    apply Finset.prod_le_prod'
    intro r hr
    obtain ⟨hr,_,hl⟩ := joint_tiny_mem hr
    apply h.span_repeat_strict hp (span_level_proper hp hs hr hl) _ hn
    have hu : (2*p+1)^(8*2^v)≤spanLevel r m :=
      le_trans ht (Nat.pow_le_pow_left (Nat.mem_primeFactors.mp hr).1.two_le _)
    apply le_trans (Nat.mul_le_mul_right _ hu)
    rw [Nat.mul_div_cancel' (span_level_dvd hr hl)]
  rw [Nat.pow_mul] at hh
  exact Nat.le_of_not_lt fun he=>Nat.not_lt_of_ge hh (Nat.pow_lt_pow_left he (Nat.two_pow_pos v).ne')

theorem joint_tiny_dvd (_hp : 0<p) (hz : 0<z) (hi : i∣z)
    (hr : r∈(z/i).primeFactors) (hv : r<2^v) (hm : 2^m≤(z/i).factorization r) :
    a (p*i)∣jointTiny p z m v*a z := by
  have hd := Nat.div_dvd_of_dvd hi
  have hi' := Nat.pos_of_dvd_of_pos hi hz
  have hu := Nat.div_pos (Nat.le_of_dvd hz hi) hi'
  obtain ⟨hr,h₁,_⟩ := Nat.mem_primeFactors.mp hr
  have h₂ : spanLevel r m∣z/i := (hr.pow_dvd_iff_le_factorization hu.ne').mpr hm
  have h₃ := Nat.dvd_trans h₂ hd
  have hl : r∈jointTinySet z m v := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hr,Nat.dvd_trans h₁ hd,hz.ne'⟩,hv,
      (hr.pow_dvd_iff_le_factorization hz.ne').mp h₃⟩
  have hh : i∣z/spanLevel r m := by
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_dvd_of_pos h₃ hz)
    rw [Nat.mul_div_cancel' h₃]
    exact Nat.dvd_trans (Nat.mul_dvd_mul_right h₂ _) (by rw [Nat.div_mul_cancel hi])
  apply Nat.dvd_trans (divides (Nat.mul_dvd_mul_left p hh))
  rw [←quot]
  exact Nat.mul_dvd_mul (Finset.dvd_prod_of_mem (fun r=>Q p (z/spanLevel r m)) hl)
    (divides (Nat.div_dvd_of_dvd h₃))

end A211384Rounding
#print axioms A211384Rounding.joint_tiny_mem
#print axioms A211384Rounding.joint_tiny_pos
#print axioms A211384Rounding.Prior.joint_tiny
#print axioms A211384Rounding.joint_tiny_dvd
