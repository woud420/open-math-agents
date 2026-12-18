import A211384Track20LargerArity

/-!
# The product remaining after deleting the smallest prime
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
theorem prime_gap (hp : p.Prime) (hq : q.Prime) (hl : 12≤p) (hh : p<q) :
    17≤q ∧ (q≠17 → 19≤q) ∧ (q≠17 → q≠19 → 23≤q) := by
  have ha : 13≤p := by
    by_contra! h
    rw [show p=12 by omega] at hp
    exact (by decide : ¬Nat.Prime 12) hp
  by_cases h : q=17 ∨ q=19 ∨ 23≤q
  · omega
  have : q=14 ∨ q=15 ∨ q=16 ∨ q=18 ∨ q=20 ∨ q=21 ∨ q=22 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert hq <;> decide

theorem tri_prod_four {s : Finset ℕ} (hc : 4≤ s.card)
    (ha : ∀ q ∈ s, 17≤q ∧ (q≠17 → 19≤q) ∧ (q≠17 → q≠19 → 23≤q)) :
    150000≤ ∏ q ∈ s, q := by
  let t := s.erase 17
  let u := t.erase 19
  have hb : t.card+1≥s.card := by
    by_cases h : 17∈s
    · unfold t;rw [Finset.card_erase_of_mem h];omega
    · unfold t;rw [Finset.erase_eq_of_notMem h];omega
  have hd : u.card+1≥t.card := by
    by_cases h : 19∈t
    · unfold u;rw [Finset.card_erase_of_mem h];omega
    · unfold u;rw [Finset.erase_eq_of_notMem h];omega
  have hu : 23^u.card ≤ ∏ q ∈ u, q := by
    rw [←Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro q hq
    obtain ⟨hq',hq⟩ := Finset.mem_erase.mp hq
    obtain ⟨hq'',hq⟩ := Finset.mem_erase.mp hq
    exact (ha q hq).2.2 hq'' hq'
  have ht : 19*23^(t.card-1) ≤ ∏ q ∈ t, q := by
    by_cases h : 19∈t
    · rw [←Finset.mul_prod_erase t (fun i => i) h]
      exact Nat.mul_le_mul_left 19 ((Nat.pow_le_pow_right (by decide : 0<23) (by omega : t.card-1≤u.card)).trans hu)
    have he : u=t := Finset.erase_eq_of_notMem h
    rw [he] at hu
    apply le_trans (Nat.mul_le_mul_right _ (by decide : 19≤23))
    rw [←pow_succ',Nat.sub_add_cancel (show 1≤t.card by omega)]
    exact hu
  by_cases h : 17∈s
  · rw [←Finset.mul_prod_erase s (fun i => i) h]
    have := Nat.pow_le_pow_right (by decide : 0<23) (show 2≤t.card-1 by omega)
    change 150000≤17*(∏ q ∈ t, q)
    omega
  have he : t=s := Finset.erase_eq_of_notMem h
  rw [he] at ht
  have := Nat.pow_le_pow_right (by decide : 0<23) (show 3≤ s.card-1 by omega)
  omega

end A211384Track20
#print axioms A211384Track20.prime_gap
#print axioms A211384Track20.tri_prod_four
