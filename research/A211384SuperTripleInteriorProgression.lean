import A211384SuperTripleInteriorAligned

/-!
# Consecutive multiples of every prescribed divisor inside the doubling interval
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Interior

variable {n m u v w i j k K b c : ℕ}

def Aligned (n p x K : ℕ) : Prop :=
  ∃ d, x<d ∧ d≤3*x ∧ d^2<a d-a (d-1) ∧ ¬IsPrimePow d ∧
    K*a d < d*(a d-a (d-1)) ∧ a (d-1)/M d+1 ≤ d/K ∧
    (Progression n p d 2100 K ∨ Progression n p d 1280 K)

theorem aligned (hk : 0<K) :
    ∃ T : ℕ, 0<T ∧ ∀ p m : ℕ, 0<p → T≤m → Q 2 (p*m)=2 →
      Aligned (p*m) p (m/(2000*K)+1) K := by
  obtain ⟨T,hT,h⟩ := specified hk
  have hpos : 0<T := by omega
  refine ⟨T*(2000*K),by positivity,?_⟩
  intro p m hp hm hv
  let x := m/(2000*K)+1
  have hz : 0<2000*K := by omega
  have hm₀ : 0<m := lt_of_lt_of_le (by positivity) hm
  have hx : T≤x := ((Nat.le_div_iff_mul_le hz).mpr hm).trans (Nat.le_succ _)
  have h₁ : m≤2000*K*x := (Nat.lt_mul_div_succ m hz).le
  have h₂ : 100*(2000*K*x)≤101*m := by
    have h₀ := (Nat.mul_le_mul_right (2000*K) hT).trans hm
    have := Nat.mul_div_le m (2000*K)
    unfold x
    rw [mul_add,mul_one]
    omega
  have h₃ : p*m≤x*(2000*K*p) := (Nat.mul_le_mul_left p h₁).trans_eq (by ring)
  have h₄ : 100*(x*(2000*K*p))≤101*(p*m) := by
    convert Nat.mul_le_mul_left p h₂ using 1 <;> ring
  rcases h _ _ _ hx (Nat.mul_pos hp hm₀) h₃ h₄ hv with ha|ha
  · obtain ⟨d,hd,hu,hm₁,hm₂,h₅,h₆,h₇⟩ := prescribed hk ha
    exact ⟨d,hd,hu,hm₁,hm₂,h₅,h₆,.inl h₇⟩
  obtain ⟨d,hd,hu,hm₁,hm₂,h₅,h₆,h₇⟩ := prescribed hk ha
  exact ⟨d,hd,hu,hm₁,hm₂,h₅,h₆,.inr h₇⟩

end Interior

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Interior.aligned
