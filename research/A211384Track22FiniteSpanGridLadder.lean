import Mathlib.NumberTheory.ArithmeticFunction.Misc
import A211384Track22FiniteSpanGridPrice

/-!
# Only logarithmically many prime powers in the divisor count
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {i B : Nat}

def spanLadder (x r : Nat) := (x.factorization r).log2+1
def spanLength (x : Nat) := ∑ r∈x.primeFactors,spanLadder x r
def spanWidth (x : Nat) := x.divisors.card.log2

theorem span_length_count (x : Nat) : x.primeFactors.card≤spanLength x := by
  rw [spanLength]
  have h : (∑ _∈x.primeFactors,1)≤ ∑ r∈x.primeFactors,spanLadder x r :=
    Finset.sum_le_sum fun r _=>by unfold spanLadder;omega
  simpa using h

theorem span_length_bound (hx : 1<x) :
    0<spanLength x ∧ spanLength x≤2*spanWidth x := by
  have h₀ := Nat.zero_lt_of_lt hx
  have hc : 0<spanLength x := Nat.lt_of_lt_of_le
    (Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hx)) (span_length_count x)
  refine ⟨hc,?_⟩
  have h₃ : x.primeFactors.card≤spanWidth x := by
    have h₄ : (∏ _∈x.primeFactors,2)≤ ∏ r∈x.primeFactors, (x.factorization r+1) := by
      apply Finset.prod_le_prod'
      intro r hr
      obtain ⟨hr,hd,hn⟩ := Nat.mem_primeFactors.mp hr
      have := hr.factorization_pos_of_dvd hn hd
      omega
    rw [Finset.prod_const,←Nat.card_divisors h₀.ne'] at h₄
    rw [spanWidth,Nat.log2_eq_log_two]
    exact (Nat.le_log_iff_pow_le (by decide) (by
      have := Nat.two_pow_pos x.primeFactors.card;omega)).mpr h₄
  have h₄ : (∏ r∈x.primeFactors, 2^(x.factorization r).log2)≤
      ∏ r∈x.primeFactors, (x.factorization r+1) := by
    apply Finset.prod_le_prod'
    intro r hr
    obtain ⟨hr,hd,hn⟩ := Nat.mem_primeFactors.mp hr
    exact Nat.le_trans (Nat.log2_self_le (hr.factorization_pos_of_dvd hn hd).ne') (Nat.le_succ _)
  rw [Finset.prod_pow_eq_pow_sum,←Nat.card_divisors h₀.ne'] at h₄
  have h₅ : (∑ r∈x.primeFactors,(x.factorization r).log2)≤spanWidth x := by
    rw [spanWidth,Nat.log2_eq_log_two]
    exact (Nat.le_log_iff_pow_le (by decide) (Finset.card_pos.mpr (show x.divisors.Nonempty from ⟨_,Nat.mem_divisors_self _ h₀.ne'⟩)).ne').mpr h₄
  unfold spanLength spanLadder
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_one]
  omega

end A211384Rounding
#print axioms A211384Rounding.span_length_count
#print axioms A211384Rounding.span_length_bound
