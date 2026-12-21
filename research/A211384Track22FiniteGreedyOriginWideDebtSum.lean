import A211384Track22FiniteGreedyOriginWideDebtRest

/-!
# Summing the valuation layers without counting a multiplier twice
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {S U V : Finset Nat} {f g : Nat→Nat}

theorem origin_line_count (d : Nat) (U : Finset Nat) :
    (U.filter (fun w=>w+1≤d)).card≤d := by
  apply le_trans _ (Finset.card_range d).le
  apply Finset.card_le_card
  intro w hw
  exact Finset.mem_range.mpr (Finset.mem_filter.mp hw).2

theorem origin_line_layers (U : Finset Nat) (f : Nat→Nat) (m : Nat) :
    (∑ w∈Finset.range m,(U.filter (fun d=>w+1≤f d)).card)≤∑ d∈U,f d := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro d _
  rw [←Finset.card_filter]
  exact origin_line_count _ _

theorem origin_line_layers_eq (V : Finset Nat) (g : Nat→Nat) (hm : ∀ d∈V,g d≤m) :
    (∑ w∈Finset.range m,(V.filter (fun d=>w+1≤g d)).card)=∑ d∈V,g d := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [←Finset.card_filter]
  have h₁ : (Finset.range m).filter (fun w=>w+1≤g d)=Finset.range (g d) := by
    ext w
    simp only [Finset.mem_filter,Finset.mem_range]
    have := hm d hd
    omega
  rw [h₁,Finset.card_range]

theorem origin_line_sum
    (h : ∀ k∈V,∀ w,0<w → w≤g k → k+1≤(U.filter (fun d=>w≤f d)).card) :
    (∑ k∈V,g k)≤∑ d∈U,f d := by
  rcases V.eq_empty_or_nonempty with h₀|h₀
  · rw [h₀,Finset.sum_empty];omega
  obtain ⟨m,hm,h₁⟩ := Finset.exists_max_image V g h₀
  rw [←origin_line_layers_eq V g h₁]
  apply le_trans _ (origin_line_layers U f (g m))
  apply Finset.sum_le_sum
  intro w _
  apply le_trans _ (Finset.card_range _).le
  apply Finset.card_le_card
  intro k hk
  obtain ⟨hk,he⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_range.mpr (h _ hk _ (Nat.succ_pos _) he)

end A211384Rounding
#print axioms A211384Rounding.origin_line_count
#print axioms A211384Rounding.origin_line_layers
#print axioms A211384Rounding.origin_line_layers_eq
#print axioms A211384Rounding.origin_line_sum
