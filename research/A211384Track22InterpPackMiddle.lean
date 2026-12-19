import A211384Track22InterpPackData
import A211384Track22InterpShiftTwelve

/-!
# Transferring the checked finite inequalities to the original sequence
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem pack_values :
    571536*a 796 < a 2388 ∧ 571536*a 956 < a 2868 ∧
    37*a 2387 ≤ a 2820 ∧ 37*a 1749 ≤ a 2280 ∧ 36*a 95*a 95 < a 1000 := by
  obtain ⟨hp,h₁,h₂,h₃,h₄,h₅,_⟩ := pack_certificate
  have ht := fun (i : Nat) (hi : i<2866+3)=>pscompute_get hp hi
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [←ht 796 (by decide),←ht 2388 (by decide)];exact h₁
  · rw [←ht 956 (by decide),←ht 2868 (by decide)];exact h₂
  · rw [←ht 2387 (by decide),←ht 2820 (by decide)];exact h₃
  · rw [←ht 1749 (by decide),←ht 2280 (by decide)];exact h₄
  rw [←ht 95 (by decide),←ht 1000 (by decide)];exact h₅

theorem pack_table (hi : 96≤i) (hl : i<2388) : 37≤Q 2 i := by
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<i))
  rw [quot]
  by_cases hh : i<1140
  · obtain ⟨hp,_,_,_,_,_,hh',_⟩ := pack_certificate
    have ht := of_decide_eq_true (List.all_eq_true.mp hh' i (List.mem_range.mpr hh)) hi
    rwa [pscompute_get hp (by omega),pscompute_get hp (by omega)] at ht
  obtain ⟨_,_,h₁,h₂,_⟩ := pack_values
  by_cases hg : i≤1749
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hg))
      (Nat.le_trans h₂ (term_mono (by omega)))
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega)))
    (Nat.le_trans h₁ (term_mono (by omega)))

theorem pack_initial (hi : 26≤i) (hl : i<96) : a i≤2*a (i-1) := by
  obtain ⟨hp,_,_,_,_,_,_,hh,_⟩ := pack_certificate
  have ht := of_decide_eq_true (List.all_eq_true.mp hh i (List.mem_range.mpr hl)) hi
  rwa [pscompute_get hp (by omega),pscompute_get hp (by omega)] at ht

theorem pack_low (hi : 0<i) (hl : i<48) : Q 2 i≤21 := by
  obtain ⟨hp,_,_,_,_,_,_,_,hh,_⟩ := pack_certificate
  have ht := of_decide_eq_true (List.all_eq_true.mp hh i (List.mem_range.mpr hl))
  rw [pscompute_get hp (by omega),pscompute_get hp (by omega)] at ht
  apply Nat.le_of_mul_le_mul_right _ (positive hi)
  rwa [quot]

theorem pack_outer (hi : 3≤i) (ho : ¬2∣i) (hl : i<24) :
    a (2*i)≤37*(a (i/2)+i/2) := by
  obtain ⟨hp,_,_,_,_,_,_,_,_,hh⟩ := pack_certificate
  have ht := of_decide_eq_true (List.all_eq_true.mp hh i (List.mem_range.mpr hl)) hi ho
  rwa [pscompute_get hp (by omega),pscompute_get hp (by omega)] at ht

end A211384Rounding
#print axioms A211384Rounding.pack_values
#print axioms A211384Rounding.pack_table
#print axioms A211384Rounding.pack_initial
#print axioms A211384Rounding.pack_low
#print axioms A211384Rounding.pack_outer
