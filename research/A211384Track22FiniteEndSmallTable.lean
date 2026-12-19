import A211384Track22FiniteEndSmallHigh
import A211384Track22InterpPackThirtySeven

/-!
# Finite certificates for growth and for the interval obstruction
-/
namespace A211384Rounding

variable {p q r x n d u v : Nat}

def small_table (f : Nat → Nat) :=
  (List.range 2869).all (fun i=>decide (30≤ i → i*f i≤f (i/2)*f (5*i/6)))=true ∧
  (List.range 324).all (fun i=>decide (40≤ i → 21*i≤f i))=true ∧
  (List.range 324).all (fun i=>decide (14≤ i → 7*i*i≤37*f i))=true ∧
  (List.range 324).all (fun i=>decide (18≤ i → i≠20 → 13*((i-2)*i)≤37*f i))=true

set_option maxRecDepth 50000 in
set_option maxHeartbeats 180000000 in
theorem small_table_certificate :
    small_table (psget (pscompute 2866)) := by
  unfold small_table
  decide +kernel

theorem small_table_values : small_table a := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := small_table_certificate
  have ha (i : Nat) (hi : i<2869) := pscompute_get pack_certificate.1 hi
  refine ⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_,
    List.all_eq_true.mpr ?_⟩
  · intro i hi
    have hh := List.mem_range.mp hi
    have ht := of_decide_eq_true (List.all_eq_true.mp h₁ i hi)
    rw [ha i hh,ha (i/2) (by omega),ha (5*i/6) (by omega)] at ht
    exact decide_eq_true ht
  · intro i hi
    have hh := List.mem_range.mp hi
    have ht := of_decide_eq_true (List.all_eq_true.mp h₂ i hi)
    rw [ha i (by omega)] at ht
    exact decide_eq_true ht
  · intro i hi
    have hh := List.mem_range.mp hi
    have ht := of_decide_eq_true (List.all_eq_true.mp h₃ i hi)
    rw [ha i (by omega)] at ht
    exact decide_eq_true ht
  intro i hi
  have hh := List.mem_range.mp hi
  have ht := of_decide_eq_true (List.all_eq_true.mp h₄ i hi)
  rw [ha i (by omega)] at ht
  exact decide_eq_true ht

end A211384Rounding
#print axioms A211384Rounding.small_table_certificate
#print axioms A211384Rounding.small_table_values
