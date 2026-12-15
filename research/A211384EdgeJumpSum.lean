import A211384EdgeSeven

/-!
# Summing forced increases for arbitrary dilations

At a prime t the numerator and previous numerator of Qₖ differ by
more than every common divisor of a(k(t−1)) and a(kt−1). If that
divisor reaches Qₖ(t), the difference exceeds a(t). Summing over
any finite set of eligible primes gives a weighted counting bound.
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {k t m j n b : ℕ}

theorem arb_jump (hk : 2≤k) (ht : 3≤t) (hp : t.Prime)
    (h₁ : b∣a (k*(t-1))) (h₂ : b∣a (k*t-1)) (hu : mult k t ≤ b) :
    mult k (t-1)< mult k t ∧ a (k*(t-1)) + a t < a (k*t) := by
  have h₀ := OMA.A211384.prime_increment t ht hp
  have h₃ := increasing (show k*(t-1)<k*t-1 by rw [Nat.mul_sub,mul_one];have := Nat.mul_le_mul hk ht;omega)
  have h₄ := increasing (show k*t-1<k*t by exact Nat.sub_lt (by positivity) (by decide))
  have h₅ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₃) (Nat.dvd_sub h₂ h₁)
  have h₆ : mult k (t-1)< mult k t := by
    by_contra! h
    have h' := Nat.mul_le_mul_right (a (t-1)) h
    rw [←mult_eq k (t-1)] at h'
    rw [mult_eq k t,h₀,mul_add,mul_one] at h₄
    omega
  have h₇ := Nat.mul_le_mul_right (a (t-1)) (show mult k (t-1)+1 ≤ mult k t by omega)
  have h₈ := mult_lower hp.pos k
  rw [add_mul,one_mul,←mult_eq k (t-1)] at h₇
  rw [mult_eq k t,h₀,mul_add,mul_one]
  exact ⟨h₆,by omega⟩

theorem arb_sum (hk : 2≤k) (hm : 2≤ m) (hi : k*m≤n)
    (P : Finset ℕ)
    (hP : ∀ t∈P, t.Prime ∧ m<t ∧ k*t≤n ∧
      ∃ b, b∣a (k*(t-1)) ∧ b∣a (k*t-1) ∧ mult k t≤b) :
    a (k*m)+(∑ t∈P, (a t+1)) ≤ a n := by
  induction P using Finset.strongInductionOn generalizing n with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with hh | hh
    · subst P;simpa using increasing.monotone hi
    let t := P.max' hh
    have ht : t∈P := P.max'_mem _
    obtain ⟨hp,hl,hu,b,h₁,h₂,h₃⟩ := hP t ht
    have h₀ := ih (P.erase t) (erase_ssubset ht) (n:=k*(t-1))
      (Nat.mul_le_mul_left _ (by omega)) (by
      intro x hx
      obtain ⟨h₄,h₅⟩ := mem_erase.mp hx
      have h₆ : x≤t := P.le_max' _ h₅
      obtain ⟨hp,hl,_,hc⟩ := hP x h₅
      exact ⟨hp,hl,Nat.mul_le_mul_left _ (by omega),hc⟩)
    have h₄ := increasing.monotone hu
    have h₅ := (arb_jump hk (by omega) hp h₁ h₂ h₃).2
    rw [←sum_erase_add _ _ ht]
    omega

theorem arb_count (hk : 2≤k) (hm : 2≤ m) (hi : k*m≤n)
    (P : Finset ℕ)
    (hP : ∀ t∈P, t.Prime ∧ m<t ∧ k*t≤n ∧ b∣a (k*(t-1)) ∧ b∣a (k*t-1)) :
    b*a m < a n ∨ a (k*m)+P.card*(a m+2) ≤ a n := by
  rcases lt_or_ge (b*a m) (a n) with h|h
  · exact .inl h
  right
  have h₀ := arb_sum hk hm hi P (by
    intro t ht
    obtain ⟨hp,hl,hu,h₁,h₂⟩ := hP t ht
    refine ⟨hp,hl,hu,b,h₁,h₂,?_⟩
    apply Nat.le_of_mul_le_mul_right _ (pos t hp.pos)
    rw [←mult_eq]
    exact ((increasing.monotone hu).trans h).trans
      (Nat.mul_le_mul_left _ (increasing.monotone hl.le)))
  apply le_trans _ h₀
  apply Nat.add_le_add_left
  rw [show P.card*(a m+2)=∑ _∈P,(a m+2) by simp]
  apply sum_le_sum
  intro t ht
  have := increasing (hP t ht).2.1
  omega

theorem arb_half_count (hk : 2≤k) (hm : 13≤ m) (hi : k*m≤4*m-2)
    (ha : a (2*m)=2*a (2*m-1)+1) (hw : mult 2 (2*m-1)=3)
    (P : Finset ℕ)
    (hP : ∀ t∈P, t.Prime ∧ m<t ∧ k*t≤4*m-2 ∧ b∣a (k*(t-1)) ∧ b∣a (k*t-1)) :
    2*b<3*mult 2 m ∨ 2*(mult k m+P.card)<3*mult 2 m := by
  have h₁ : 2*a (4*m-2)<3*mult 2 m*a m := by
    rw [show 4*m-2=2*(2*m-1) by omega,mult_eq 2 (2*m-1),hw,mul_assoc,←mult_eq]
    omega
  rcases arb_count hk (by omega : 2≤ m) hi P hP with h|h
  · left
    apply Nat.lt_of_mul_lt_mul_right (show 2*b*a m<3*mult 2 m*a m from ?_)
    rw [mul_assoc 2]
    omega
  rw [mult_eq k m,mul_add] at h
  right
  apply Nat.lt_of_mul_lt_mul_right (show 2*(mult k m+P.card)*a m<3*mult 2 m*a m from ?_)
  rw [mul_assoc 2,add_mul]
  omega

#print axioms arb_jump
#print axioms arb_sum
#print axioms arb_count
#print axioms arb_half_count
end A211384Edge
