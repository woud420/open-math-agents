import A211384ShortAPFactorial

/-!
# Bounding the product of primes in one arithmetic progression
-/
noncomputable section
namespace A211384Short
open Finset Real
set_option maxHeartbeats 2800000
set_option maxRecDepth 15000

variable {K n b x : ℕ} {S : Finset ℕ}

/-- Large primes in the progression are coprime to the factorial already
accounted for by the small prime powers. -/
theorem ap_product (hK : 0<K) (hx : ∀ i ∈ range n, K*(b+i)+1 ≤ x)
    (hs : ∀ p ∈ S, p.Prime ∧ n<p ∧ ∃ i ∈ range n, K*(b+i)+1=p) :
    (∏ p ∈ S, p)*n.factorial ≤ (K*x)^n := by
  let P := ∏ i ∈ range n, (K*(b+i)+1)
  have hP : 0<P := prod_pos (fun _ _ => by omega)
  have h₁ : S ⊆ P.primeFactors := by
    intro p hp
    obtain ⟨h,_,i,hi,h'⟩ := hs p hp
    refine Nat.mem_primeFactors.mpr ⟨h,?_,hP.ne'⟩
    rw [←h']
    exact dvd_prod_of_mem (fun i => K*(b+i)+1) hi
  have h₂ := (prod_dvd_prod_of_subset S P.primeFactors (fun p => p) h₁).trans
    (Nat.prod_primeFactors_dvd P)
  have h₃ : Nat.Coprime (∏ p ∈ S, p) n.factorial :=
    Nat.Coprime.prod_left (fun p hp => (hs p hp).1.coprime_factorial_of_lt (hs p hp).2.1)
  have h₄ := h₃.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_right h₂ (K^n)) (ap_factorial K n b)
  have h₅ := Nat.le_of_dvd (Nat.mul_pos (pow_pos hK n) hP) h₄
  have h₆ : P ≤ ∏ _i ∈ range n, x := by
    unfold P
    exact prod_le_prod' hx
  rw [prod_const,card_range] at h₆
  rw [mul_pow]
  exact h₅.trans (Nat.mul_le_mul_left _ h₆)

end A211384Short
#print axioms A211384Short.ap_product
