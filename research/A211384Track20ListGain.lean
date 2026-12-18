import A211384Track20GrowthPower

/-!
# Iterating a growth test over arbitrary factors without coprimality
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
def jumpAt (d : ℕ) := a d-a (d-1)

theorem step_gain (hx : 27≤x) (hy : 2≤y)
    (he : ¬Decrease N) (hl : x*y<N) :
    a x*a y<jumpAt x*a (x*y) := by
  have hs := increasing (by omega : x-1<x)
  have h₀ : 2*a (x-1)*a y<a (x*y) := by
    by_cases h : 2∣x
    · exact mixed_gain hx hy he hl.le (.inl h) (by omega)
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs.le))
      (first_gain (by omega) h hy he hl)
  have h₁ := Nat.mul_lt_mul_of_pos_right (gap_compare (by omega : 3≤x))
    (pos _ (by omega : 0<y))
  rw [mul_comm _ (a x-a (x-1)),mul_assoc] at h₁
  exact h₁.trans_le (Nat.mul_le_mul_left _ h₀.le)

theorem list_step (he : ¬Decrease N) (hy : 2≤y)
    (l : List ℕ) (hl : ∀ x∈l, 27≤x) (hu : l.prod*y<N) :
    2≤l.prod*y ∧ (l.map a).prod*a y≤(l.map jumpAt).prod*a (l.prod*y) ∧
    (l≠[] → (l.map a).prod*a y<(l.map jumpAt).prod*a (l.prod*y)) := by
  induction l with
  | nil => simp [hy]
  | cons x l ih =>
    have hx := hl _ (List.mem_cons_self ..)
    have ht : ∀ t∈l,27≤t := fun t h => hl t (List.mem_cons_of_mem x h)
    simp only [List.prod_cons,List.map_cons,mul_assoc] at hu ⊢
    have h₀ := Nat.le_mul_of_pos_left (l.prod*y) (by omega : 0<x)
    obtain ⟨h₁,h₂,_⟩ := ih ht (h₀.trans_lt hu)
    have h₃ := step_gain hx h₁ he hu
    have h₄ := Nat.mul_le_mul_left (a x) h₂
    have h₆ : 0<(l.map jumpAt).prod := by
      have h₇ : 0<(l.map a).prod := List.prod_pos (by
        intro t h
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
        exact pos _ (by have := ht _ hb;omega))
      exact Nat.pos_of_mul_pos_right ((Nat.mul_pos h₇ (pos _ (by omega))).trans_le h₂)
    have h₈ := Nat.mul_lt_mul_of_pos_left h₃ h₆
    rw [mul_left_comm (a x) (l.map jumpAt).prod] at h₄
    rw [mul_left_comm _ (jumpAt x)] at h₈
    exact ⟨h₁.trans h₀,(h₄.trans_lt h₈).le,fun _ => h₄.trans_lt h₈⟩

end A211384Track20
#print axioms A211384Track20.step_gain
#print axioms A211384Track20.list_step
