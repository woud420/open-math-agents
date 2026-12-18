import A211384Odd24Triple

namespace A211384Odd24
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}


open A211384Reflect19.Aligned

open A211384Tri A211384Odd22
variable {s : ℕ}
variable {K L H U V X Y Z B D j : ℕ}

/-- A shortened interval. Rounding down allows the same comparison
after division by an arbitrary multiplier. -/
def edge (m : ℕ) := 3*(m-1)/2

private def check (i top : ℕ) : List ℕ → Bool
  | [] => decide (top< i)
  | j::xs => decide (100≤ i ∧ i≤j ∧ j≤1666666 ∧ 4*table5 j≤table5 (edge i))
      && check (j+1) top xs

private theorem check_sound {l t : ℕ} {xs : List ℕ} (hc : check l t xs=true)
    (hl : l≤ m) (hu : m≤t) : 4*a m≤a (edge m) := by
  induction xs generalizing l with
  | nil => have := of_decide_eq_true (show decide (t<l)=true from hc);omega
  | cons j xs ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hi,hj,hj',hs⟩,hc⟩ := hc
    by_cases h : m≤j
    · rw [table_eq j (by omega) (by omega),
        table_eq (edge l) (by unfold edge;omega) (by unfold edge;omega)] at hs
      exact (Nat.mul_le_mul_left _ (increasing.monotone h)).trans (hs.trans
        (increasing.monotone (by unfold edge;omega)))
    exact ih hc (by omega)

set_option maxHeartbeats 96000000 in
theorem initial (hm : 100≤ m) (hu : m≤1666666) : 4*a m≤a (edge m) :=
  check_sound (xs:=[129,139,153,171,197,245,299,377,449,585,765,1091,1409,1829,2621,3737,
    5459,7685,11213,15469,22609,31745,45779,67031,96359,143219,210209,303029,451439,
    669239,990989,1480919,1666666]) (by decide +kernel) hm hu

structure FirstHalf (m : ℕ) : Prop where
  large : 1666666< m
  slow : a (edge m)<4*a m
  prior : ∀ i, 100≤ i → i< m → 4*a i≤a (edge i)

theorem onset (hq : 100≤q) (hs : a (edge q)<4*a q) :
    ∃ m, m≤q ∧ FirstHalf m := by
  have ex : ∃ m, 100≤ m ∧ a (edge m)<4*a m := ⟨q,hq,hs⟩
  obtain ⟨hm,he⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,Nat.find_min' ex ⟨hq,hs⟩,?_,he,?_⟩
  · exact lt_of_not_ge (fun hu => he.not_ge (initial hm hu))
  exact fun i hi hl => le_of_not_gt (fun h => Nat.find_min ex hl ⟨hi,h⟩)

theorem FirstHalf.composite (h : FirstHalf m) : ¬m.Prime := by
  intro hp
  have hm := h.large
  have h₁ := hp.eq_two_or_odd
  have h₂ := OMA.A211384.prime_increment _ (by omega) hp
  have h₃ := (show 4∣a 3 by decide).trans (term_dvd (by unfold edge;omega : 3∣edge m))
  have h₄ := (h.prior (m-1) (by omega) (by omega)).trans_lt
    (increasing (by unfold edge;omega : edge (m-1)<edge m))
  have := h.slow
  omega

end A211384Odd24
#print axioms A211384Odd24.initial
#print axioms A211384Odd24.onset
#print axioms A211384Odd24.FirstHalf.composite
