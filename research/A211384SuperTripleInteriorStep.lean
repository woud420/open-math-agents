import A211384SuperTripleInteriorFamily

/-!
# Every scale contains a common greedy step with many prime quotient falls
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Interior

variable {n m u v w i j k K b c : ℕ}

theorem simultaneous (hk : 0<K) :
    ∃ T : ℕ, 100 ≤ T ∧ ∀ n x : ℕ, T≤x → T*x≤n → Q 2 n=2 →
      ∃ (d : ℕ) (f : Fin K ↪ ℕ),
        x<d ∧ d≤3*x ∧ d^2<a d-a (d-1) ∧ ¬d.Prime ∧ a d < 2^(K+1)*(d*M d) ∧
        ∀ u, (f u).Prime ∧ n/x+1≤2*f u ∧ f u≤2*(n/x+1) ∧
          n<f u*(d-1) ∧ f u*d<2*n ∧ Q (f u) d < Q (f u) (d-1) := by
  obtain ⟨T,hT,h⟩ := common K
  obtain ⟨U,hU⟩ := eventually_atTop.mp (Uniform.block (by decide : 0<2100) hk)
  obtain ⟨V,hV⟩ := eventually_atTop.mp (Uniform.block (by decide : 0<1280) hk)
  refine ⟨T+U+V,by omega,fun n x hx hn hv => ?_⟩
  have hx₀ : 0<x := by omega
  have ht : 100*x ≤ n := (Nat.mul_le_mul_right _ (by omega : 100≤T+U+V)).trans hn
  have hy := (Nat.le_div_iff_mul_le hx₀).mpr hn
  have hu := Nat.mul_div_le n x
  rcases h n x (n/x+1) (by omega) (by omega) (Nat.lt_mul_div_succ _ hx₀).le
    (by rw [mul_add,mul_one]; omega) hv with ha|ha
  · obtain ⟨f,hf⟩ := hU (n/x+1) (by omega)
    obtain ⟨d,hd⟩ := prime_family ha f hf (.inl rfl)
    exact ⟨d,f,hd⟩
  obtain ⟨f,hf⟩ := hV (n/x+1) (by omega)
  obtain ⟨d,hd⟩ := prime_family ha f hf (.inr rfl)
  exact ⟨d,f,hd⟩

theorem greedy_large (hd : 3≤d) (h : a d < 2^(K+1)*(d*M d)) :
    a (d-1)/M d + 1 < 2^(K+1)*d := by
  apply Nat.lt_of_mul_lt_mul_right (a:=M d)
  rw [mul_assoc (2^(K+1)),←show a d=(a (d-1)/M d+1)*M d from recurrence d hd]
  exact h

end Interior

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Interior.simultaneous
#print axioms SuperGrowth.Triple.Interior.greedy_large
