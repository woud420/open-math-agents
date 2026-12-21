import A211384Track22FiniteReturnOctaveCases
import A211384Track22FiniteReturnLogTail

/-!
# Small divisors guaranteed by twenty-one additional prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option maxHeartbeats 800000 in
theorem return_octave_floor {S : Finset Nat}
    (hp : ∀ r∈S, Nat.Prime r ∧ 2<r)
    (ha : 2*(∏ r∈S, r)≤z) : 6*S.card≤Nat.log 2 z+26 := by
  let T : Finset Nat := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61}
  have ha₀ : ∀ r∈T, r≤64 := by unfold T;decide +kernel
  have ht : ∀ r∈Finset.range 64, Nat.Prime r → 2<r → r∈T := by
    unfold T;decide +kernel
  have hi : 2^76≤2*(∏ r∈T, r) := by unfold T;decide +kernel
  have hh := return_log_tail (S:=S) ha₀ (fun r hr hn=>Nat.le_of_not_lt fun hl=>
    hn (ht _ (Finset.mem_range.mpr hl) (hp _ hr).1 (hp _ hr).2))
  have he : T.card=17 := by unfold T;decide +kernel
  rw [he] at hh
  have hd : 2^(6*S.card+76)<2^(102+(Nat.log 2 z+1)) := by
    rw [Nat.pow_add,Nat.pow_add, Nat.pow_mul]
    change 64^S.card*2^76<64^17*2^(Nat.log 2 z+1)
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hi)
    rw [Nat.mul_left_comm]
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hh)
    rw [Nat.mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt ha
      (Nat.lt_pow_succ_log_self (by decide) _)) (Nat.pow_pos (by decide))
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hd
  omega

theorem return_octave_threshold {S : Finset Nat}
    (hp : ∀ r∈S, Nat.Prime r ∧ 2<r ∧ r∣z)
    (ha : 2*(∏ r∈S, r)≤z) (hm : 21≤S.card) (hz : z≠0)
    (hh : Nat.log 2 z≤8*S.card+8) :
    ∃ b u k w, 0<b ∧ 2*u≤Nat.log 2 z ∧ (b+1)*(Nat.log 2 z-2*u)≤k*b ∧
      ReturnOctave z w b ∧ w≤2^u ∧
      10+5*k+8*(2*S.card+1+2*u)≤10*Nat.log 2 z := by
  have hj := return_octave_floor (fun r hr=>⟨(hp _ hr).1,(hp _ hr).2.1⟩) ha
  obtain ⟨b,u,k,hb,hu,hk,hw,h₁⟩ := return_octave_sheet hm hj hh
  have hp' (r : Nat) (hr : r∈S) : Nat.Prime r ∧ ¬2∣r ∧ r∣z := by
    obtain ⟨ht,hl,hd⟩ := hp r hr
    exact ⟨ht,fun h=>by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two ht).mp h;omega,hd⟩
  by_contra! hc
  have hs := return_octave_sum hp' (b:=b) (u:=u) (by
    intro i hi ho
    exact Nat.not_lt_of_ge h₁ (hc b u k _ hb hu hk ho
      (Nat.pow_le_pow_right (by decide) hi)))
  have ht := return_octave_sum_upper hp' hz (u:=u)
  linarith only [hs,ht,hw]

end A211384Rounding
#print axioms A211384Rounding.return_octave_floor
#print axioms A211384Rounding.return_octave_threshold
