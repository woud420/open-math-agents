import A211384Track22FiniteSpanGridCornerLimit
import A211384Track22FiniteTieSupplyLog

/-!
# The cofactor cutoff is subpolynomial in the base at any fixed prime
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z : Nat}

theorem span_tau_price (hz : 0<z) (m : Nat) :
    z.divisors.card^m≤ (z.log2+1)^(m*2^m)*z := by
  let S := z.primeFactors
  have hh : ∀ r∈S, (z.factorization r+1)^m ≤
      (if r<2^m then (z.log2+1)^m else 1)*r^z.factorization r := by
    intro r hr
    obtain ⟨hr,hv,hn⟩ := Nat.mem_primeFactors.mp hr
    split
    · have h₀ : z.factorization r≤z.log2 := by
        apply (Nat.le_log2 hz.ne').mpr
        exact Nat.le_trans (Nat.pow_le_pow_left hr.two_le _)
          (Nat.le_of_dvd hz (Nat.ordProj_dvd ..))
      exact Nat.le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right h₀ _) _)
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos hr.pos))
    rename_i h
    rw [Nat.one_mul]
    apply Nat.le_trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=z.factorization r)) _)
    rw [←Nat.pow_mul,Nat.mul_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  have hm := Finset.prod_le_prod' hh
  rw [Finset.prod_pow,←Nat.card_divisors hz.ne', Finset.prod_mul_distrib,←Finset.prod_filter,
    Finset.prod_const,←Nat.prod_primeFactors_pow_factorization hz.ne',←Nat.pow_mul] at hm
  apply Nat.le_trans hm
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by omega)
  apply Nat.mul_le_mul_left
  have h₁ : S.filter (fun r=>r<2^m) ⊆ Finset.range (2^m) :=
    fun _ hr=>Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
  simpa only [Finset.card_range] using Finset.card_le_card h₁

theorem span_tau_root (m : Nat) :
    ∃ w, ∀ z : Nat, w≤z → z.divisors.card^m<z := by
  obtain ⟨w,hw⟩ := tie_supply_pow (2*m*2^(2*m)+1) 1 (by omega)
  refine ⟨w+2,?_⟩
  intro z hz
  have h₀ := hw z (by omega)
  have h₁ := span_tau_price (by omega : 0<z) (2*m)
  rw [Nat.pow_succ] at h₀
  have h₂ : (z.log2+1)^(2*m*2^(2*m))<z := by
    have ht : 0<z.log2 := (Nat.le_log2 (by omega : z≠0)).mpr (by omega : 2^1≤z)
    have h₃ := Nat.mul_le_mul_left ((z.log2+1)^(2*m*2^(2*m))) (by omega : 2≤z.log2+1)
    omega
  have h₃ := Nat.lt_of_le_of_lt h₁ (Nat.mul_lt_mul_of_pos_right h₂ (by omega))
  rw [Nat.mul_comm 2 m,Nat.pow_mul,← Nat.pow_two] at h₃
  exact Nat.lt_of_not_ge fun he=>Nat.not_lt_of_ge (Nat.pow_le_pow_left he 2) h₃

theorem span_limit_root (p t k : Nat) (hp : 1<p) :
    ∃ w, ∀ z : Nat, w≤z → spanLimit p z t^k<z := by
  obtain ⟨w,hw⟩ := span_tau_root (4*(t+1)*((2*p+1).log2+1)*k)
  refine ⟨w+1,?_⟩
  intro z hz
  have h₀ := Nat.pow_le_pow_left (span_reserve_bound hp (by omega : 0<z) t) k
  rw [← Nat.pow_mul] at h₀
  exact Nat.lt_of_le_of_lt h₀ (hw _ (by omega))

end A211384Rounding
#print axioms A211384Rounding.span_tau_price
#print axioms A211384Rounding.span_tau_root
#print axioms A211384Rounding.span_limit_root
