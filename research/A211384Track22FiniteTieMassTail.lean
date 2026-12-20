import A211384Track22FiniteTieMass

/-!
# A telescoping upper bound for the costs of odd prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

open Finset

theorem tie_mass_tail {s : Finset Nat} {f : Nat → Nat}
    (hf : ∀ r∈s, (f r)^2*r^3≤y) (hs : ∀ r∈s, Nat.Prime r)
    (hk : 2≤k) (hl : ∀ r∈s, k<r) :
    (∑ r∈s, f r)^2*(k-1)≤y := by
  induction s using Finset.strongInductionOn generalizing k with
  | _ s ih =>
    by_cases he : s.Nonempty
    · let r := s.min' he
      have hr : r∈s := Finset.min'_mem _ _
      have hp := hs r hr
      have ht : 2<r := Nat.lt_of_le_of_lt hk (hl _ hr)
      have hm : ∀ u∈s.erase r, r+1<u := by
        intro u hu
        obtain ⟨hne,hv⟩ := Finset.mem_erase.mp hu
        have hu' := hs u hv
        have hh : r≤u := Finset.min'_le _ _ hv
        have := hp.eq_two_or_odd
        have := hu'.eq_two_or_odd
        omega
      have hi := ih _ (Finset.erase_ssubset hr) (fun r hr=>hf r (Finset.mem_of_mem_erase hr))
        (fun r hr=>hs r (Finset.mem_of_mem_erase hr)) (by omega) hm
      rw [Nat.add_sub_cancel] at hi
      rw [←Finset.add_sum_erase _ _ hr]
      have := hl _ hr
      exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega : k-1≤r-2))
        (tie_mass_combine (hf _ hr) hi)
    simp [Finset.not_nonempty_iff_eq_empty.mp he]

end A211384Rounding
#print axioms A211384Rounding.tie_mass_tail
