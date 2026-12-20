import A211384Track22FiniteTieParentModulus

/-!
# The remaining charges have a sparse cofactor pattern
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_parent_order (z : Nat) : (tieCostList z).Pairwise (· < ·) := by
  rw [tieCostList]
  split
  · refine List.pairwise_cons.mpr ⟨?_,(Finset.sortedLT_sort _).pairwise⟩
    intro r hr
    exact (tie_odd_index (Finset.mem_filter.mp ((Finset.mem_sort _).mp hr)).1).1
  exact (Finset.sortedLT_sort _).pairwise

theorem tie_parent_index (hz : 0<z) (hr : r∈tieCostList z) :
    2≤r ∧ 0<z/r ∧ z/r<z := by
  rw [tieCostList] at hr
  split at hr
  · rename_i he
    obtain ⟨x,rfl⟩ := he
    rw [Nat.mul_div_cancel_left _ (by decide)] at hr
    rcases List.mem_cons.mp hr with rfl|hh
    · omega
    have hh := (Finset.mem_filter.mp ((Finset.mem_sort _).mp hh)).1
    have := (tie_odd_index hh).1
    have := Finset.mem_range.mp (Finset.mem_filter.mp hh).1
    exact ⟨by omega,Nat.div_pos (by omega) (by omega),Nat.div_lt_self hz (by omega)⟩
  have hh := (Finset.mem_sort _).mp hr
  exact ⟨(Nat.mem_primeFactors.mp hh).1.two_le,tie_mass_div hh⟩

theorem tie_parent_start (he : 2∣z) (hr : r∈tieCostList z) :
    r=2 ∨ tieStart r := by
  rw [tieCostList,if_pos he] at hr
  exact (List.mem_cons.mp hr).imp_right (fun hh=>(Finset.mem_filter.mp
    ((Finset.mem_sort _).mp hh)).2)

theorem tie_parent_prime (he : ¬2∣z) (hr : r∈tieCostList z) :
    3≤r ∧ ¬2∣r ∧ (3∣r → r=3) := by
  rw [tieCostList,if_neg he] at hr
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp ((Finset.mem_sort _).mp hr)
  have ht : ¬2∣r := fun h=>he (Nat.dvd_trans h hd)
  have := hp.two_le
  exact ⟨by omega,ht,fun h=>((prime_iff.mpr hp).factors 3 h).resolve_left (by decide) |>.symm⟩

end A211384Rounding
#print axioms A211384Rounding.tie_parent_order
#print axioms A211384Rounding.tie_parent_index
#print axioms A211384Rounding.tie_parent_start
#print axioms A211384Rounding.tie_parent_prime
