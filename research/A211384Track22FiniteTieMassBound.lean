import A211384Track22FiniteTieMassFront

/-!
# A uniform contraction for any finite set of prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

open Finset

theorem tie_mass_contraction {s : Finset Nat} {f : Nat → Nat}
    (hs : ∀ r∈s, Nat.Prime r) (hf : ∀ r∈s, (f r)^2*r^3≤y) :
    (10000*∑ r∈s, f r)^2≤9800^2*y := by
  let u := s.filter (fun r=>r≤31)
  let v := s.filter (fun r=>¬r≤31)
  have hu : u⊆s := Finset.filter_subset _ _
  have hv : v⊆s := Finset.filter_subset _ _
  have hh := tie_mass_front (s:=u) (f:=f) (fun r hr=>hf r (hu hr)) (fun r hr=>hs r (hu hr))
  have hw : ∑ r∈u, tieMassWeight r ≤7900 := by
    apply Nat.le_trans _ tie_mass_weights
    apply Finset.sum_le_sum_of_subset
    intro r hr
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (show r≤31 from (Finset.mem_filter.mp hr).2))
  have ht := tie_mass_tail (s:=v) (f:=f) (k:=31) (fun r hr=>hf r (hv hr))
    (fun r hr=>hs r (hv hr)) (by decide) (fun r hr=>Nat.lt_of_not_ge (Finset.mem_filter.mp hr).2)
  have hm : (10000*∑ r∈v, f r)^2≤1900^2*y := by
    rw [Nat.mul_pow]
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ ht)
    rw [Nat.mul_left_comm]
    omega
  have he : (∑ r∈u, f r)+(∑ r∈v, f r)=∑ r∈s, f r := Finset.sum_filter_add_sum_filter_not ..
  rw [←he,Nat.mul_add]
  exact tie_mass_add (Nat.le_trans hh (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw 2))) hm

end A211384Rounding
#print axioms A211384Rounding.tie_mass_contraction
