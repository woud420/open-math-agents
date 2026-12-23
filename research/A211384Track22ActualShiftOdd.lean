import A211384Track22ActualShiftLevel
import Mathlib.NumberTheory.Divisors

/-!
# Counting composite crossings of the same quotient level
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

def largeFalls (p z y : ℕ) : Finset ℕ :=
  (range (y+1)).filter fun i => z < i ∧ ¬i.Prime ∧
    Q p i < Q p z ∧ Q p z ≤ Q p (i-1) ∧ a z < a i-a (i-1)

theorem count_windows (h : Peak p q z) (hw : Widest p q z)
    (ho : p ≠ 2 ∨ ¬2 ∣ z) (hq : z < q) :
    (z.divisors.filter fun x => (p+2)*z ≤ q*x).card ≤ (largeFalls p z (q*z)).card := by
  classical
  let l := z.divisors.filter fun x => (p+2)*z ≤ q*x
  have div (x) (hx : x ∈ l) : x ∣ z := (Nat.mem_divisors.mp (mem_filter.mp hx).1).1
  have hex (x : ℕ) : ∃ i, x ∈ l → WindowHit p z (q*x) i := by
    by_cases hx : x ∈ l
    · obtain ⟨i,hi⟩ := wide_window h hw ho hq (div x hx) (mem_filter.mp hx).2
      exact ⟨i,fun _ => hi⟩
    exact ⟨0,fun h' => False.elim (hx h')⟩
  choose f hf using hex
  refine card_le_card_of_injOn f ?_ ?_
  · intro x hx
    obtain ⟨hz,hi,_,g,hp,hl,_⟩ := hf x hx
    have ht := Nat.mul_le_mul_left q (Nat.le_of_dvd (by have := h.base;omega) (div x hx))
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hz,hp,g.low _ le_rfl hi,g.high,hl⟩
  intro x hx y hy he
  rcases Nat.lt_trichotomy x y with hl|hl|hl
  · exact False.elim ((ordered_windows ho hq (div _ hx) (div _ hy) hl (hf _ hx) (hf _ hy)).ne he)
  · exact hl
  exact False.elim ((ordered_windows ho hq (div _ hy) (div _ hx) hl (hf _ hy) (hf _ hx)).ne he.symm)

theorem count_all_divisors (h : Peak p q z) (hw : Widest p q z)
    (ho : p ≠ 2 ∨ ¬2 ∣ z) (hq : (p+2)*z ≤ q) :
    z.divisors.card ≤ (largeFalls p z (q*z)).card := by
  have hz := h.base
  have hi := lt_index (show 1 < p+2 by omega) (show 0 < z by omega)
  have ht := count_windows h hw ho (by omega)
  rwa [filter_true_of_mem (fun x hx =>
    hq.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_dvd_of_pos
      (Nat.mem_divisors.mp hx).1 (by omega))))] at ht

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.count_windows
#print axioms A211384Rounding.LastFall.count_all_divisors
