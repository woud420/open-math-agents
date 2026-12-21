import A211384Track22FiniteJointLossMildReset

/-!
# Paying all divisors when the first deletion resets
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_reset_fee (he : (5*(7*x)).primeFactors={5,7,11,13,17,19}) (hx : 0<x)
    (hq : IsPrime q) (ha : a (q*(7*x))=modulus (q*(7*x))) (hn : ¬25∣5*(7*x)) :
    a (q*(7*x))*(a (q*(x/11))*a (q*(x/13))*a (q*(x/17))*a (q*(x/19))*a x)≤
      a (q*(7*(x/11)))*a (q*(7*(x/13)))*a (q*(7*(x/17)))*a (q*(7*(x/19)))*a (7*x)*a (q*x) := by
  have hd {r : Nat} (hr : r∈(5*(7*x)).primeFactors) (hl : 11≤r) : r∣x := by
    obtain ⟨hr,ht,_⟩ := Nat.mem_primeFactors.mp hr
    exact (hr.dvd_mul.mp ((hr.dvd_mul.mp ht).resolve_left
      (fun hg=>by have := Nat.le_of_dvd (by decide : 0<5) hg;omega))).resolve_left
      (fun hg=>by have := Nat.le_of_dvd (by decide : 0<7) hg;omega)
  have hr := hd (show 11∈(5*(7*x)).primeFactors by rw [he];decide) (by decide)
  have hs := hd (show 13∈(5*(7*x)).primeFactors by rw [he];decide) (by decide)
  have ht := hd (show 17∈(5*(7*x)).primeFactors by rw [he];decide) (by decide)
  have hu := hd (show 19∈(5*(7*x)).primeFactors by rw [he];decide) (by decide)
  have hk := Nat.zero_lt_of_lt hq.large
  have hh : ∀ b, IsPrime b → b∣q*x → b≠7 → b=11 ∨ b=13 ∨ b=17 ∨ b=19 ∨ b=q := by
    intro b hb hd hh
    rcases (prime_iff.mp hb).dvd_mul.mp hd with hd|hd
    · exact .inr (.inr (.inr (.inr ((hq.factors _ hd).resolve_left (prime_iff.mp hb).ne_one))))
    have hi := Nat.mem_primeFactors.mpr ⟨prime_iff.mp hb,
      Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd hd 7) 5,Nat.ne_of_gt (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hx))⟩
    rw [he] at hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    have hm : b≠5 := by
      rintro rfl
      exact hn (Nat.mul_dvd_mul (Nat.dvd_refl 5) (Nat.dvd_mul_left_of_dvd hd 7))
    rcases hi with h|h|h|h|h|h <;> first | contradiction | simp [h]
  rw [Nat.mul_left_comm q 7] at ha
  have hb := joint_reset_six (p:=7) (prime_iff.mpr (by decide)) (Nat.mul_pos hk hx) ha
    (Nat.dvd_mul_left_of_dvd hr q) (Nat.dvd_mul_left_of_dvd hs q)
    (Nat.dvd_mul_left_of_dvd ht q) (Nat.dvd_mul_left_of_dvd hu q) (Nat.dvd_mul_right ..) hh
  rw [Nat.mul_div_cancel_left _ hk,Nat.mul_div_assoc _ hr,Nat.mul_div_assoc _ hs,
    Nat.mul_div_assoc _ ht,Nat.mul_div_assoc _ hu] at hb
  rw [Nat.mul_left_comm q 7,Nat.mul_left_comm q 7,Nat.mul_left_comm q 7,
    Nat.mul_left_comm q 7,Nat.mul_left_comm q 7]
  exact hb

end A211384Rounding
#print axioms A211384Rounding.joint_reset_fee
