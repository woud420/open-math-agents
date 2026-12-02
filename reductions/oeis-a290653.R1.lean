import OMAStatements.S_oeis_a290653

namespace OMA.R_oeis_a290653_R1

open OMA.S_oeis_a290653

/-- The construction in Figure 8 of Drápal and Hämäläinen, arXiv:0910.5199. -/
def H1 : Prop := HasPerfectDissection 15

/-- The lower bound from the classification of dissections with fewer than 15 tiles. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n < 15 → ¬ HasPerfectDissection n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a290653.main := by
  intro build exclude
  refine ⟨⟨by decide, build⟩, ?_⟩
  intro n hn
  exact le_of_not_gt (fun h => exclude n hn.1 h hn.2)

end OMA.R_oeis_a290653_R1
