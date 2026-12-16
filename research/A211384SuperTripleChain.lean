import A211384SuperTriplePowers

/-!
# Splitting a decrease along powers of three and five
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}
namespace Narrow
open Finset

def base (i k : ℕ) := 3^(min k i)*5^(k-i)
def scale (i k : ℕ) := if k < i then 3 else 5

theorem start (i : ℕ) : base i 0 = 1 := by simp [base]

theorem finish (i j : ℕ) : base i (i+j) = 3^i*5^j := by simp [base]

theorem shift (i k : ℕ) : base i (k+1) = scale i k * base i k := by
  unfold base scale
  split
  · rename_i hk
    rw [min_eq_left (by omega : k+1≤ i),min_eq_left hk.le,
      show k+1-i=0 by omega,show k-i=0 by omega,pow_zero,mul_one,mul_one,pow_succ']
  · rename_i hk
    rw [min_eq_right (by omega : i≤k+1),min_eq_right (by omega : i≤k),
      show k+1-i=k-i+1 by omega,pow_succ',mul_left_comm]

theorem base_pos (i k : ℕ) : 0<base i k := by unfold base; positivity

theorem base_monotone (i : ℕ) : Monotone (base i) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [shift]
  exact Nat.le_mul_of_pos_left _ (by unfold scale;split <;> omega)

/-- A total loss exceeding Bⁿ forces a loss exceeding B on some link. -/
theorem split_loss (i n : ℕ) (h : B^n*Q x (base i n*d)<Q x d) :
    ∃ k ∈ range n, B*Q x (scale i k*(base i k*d)) < Q x (base i k*d) := by
  induction n with
  | zero => simp [start] at h
  | succ n ih =>
    by_cases h₀ : B^n*Q x (base i n*d)<Q x d
    · obtain ⟨k,hk,hk'⟩ := ih h₀
      exact ⟨k,mem_range.mpr (by have := mem_range.mp hk;omega),hk'⟩
    refine ⟨n,mem_range.mpr (by omega),?_⟩
    by_contra! h₁
    rw [shift,pow_succ,mul_assoc (B^n),mul_assoc (scale i n)] at h
    exact h.not_ge ((not_lt.mp h₀).trans (Nat.mul_le_mul_left _ h₁))

theorem many_links {i n : ℕ} (hn : 0<n) (s : Finset ℕ)
    (h : ∀ d∈s, B^n*Q x (base i n*d)<Q x d) :
    ∃ k ∈ range n, ∃ t : Finset ℕ, t ⊆ s ∧ s.card ≤ n*t.card ∧
      ∀ d∈t, B*Q x (scale i k*(base i k*d)) < Q x (base i k*d) := by
  let f := fun k => s.filter (fun d => B*Q x (scale i k*(base i k*d)) < Q x (base i k*d))
  have hs : s ⊆ (range n).biUnion f := by
    intro d hd
    obtain ⟨k,hk,h₀⟩ := split_loss i n (h d hd)
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hd,h₀⟩⟩
  obtain ⟨k,hk,hm⟩ := exists_max_image (range n) (fun k => (f k).card)
    ⟨0,mem_range.mpr hn⟩
  have ht := sum_le_card_nsmul (range n) (fun k => (f k).card) _ hm
  rw [card_range,smul_eq_mul] at ht
  exact ⟨k,hk,f k,filter_subset ..,(card_le_card hs).trans (card_biUnion_le.trans ht),
    fun _ hd => (mem_filter.mp hd).2⟩

end Narrow
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Narrow.many_links
