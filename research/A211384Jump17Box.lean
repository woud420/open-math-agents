import A211384Jump17Isolated

/-!
# Finite costs for a solitary prime
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 20000000
set_option maxRecDepth 1200
variable {N n p q r d u v z m x y k C H i B : ℕ}

theorem seed_two (hd : 500≤d) (hu : d≤2500000) : 2^8≤ mult 2 d := by
  by_cases hl : d≤250000
  · have := double_seed hd hl
    omega
  have := wide_seed (d:=d) (by omega) hu
  omega

theorem seed_three (hd : 1000≤d) (hu : d≤1664100) : 2^23≤ mult 3 d := by
  by_cases hl : 60000≤d
  · have := triple_floor hl hu
    omega
  have h : 2^23*a d < a (3*d) := triCover_sound (top:=60000)
    (xs:=[1139,1175,1253,1373,1579,1779,2141,2939,4259,7409,14039,31745,60000])
    (by decide +kernel) hd (by omega)
  rw [mult_eq] at h
  exact (Nat.lt_of_mul_lt_mul_right h).le

theorem thousand : a 1000 ≤ 2^40 := by
  rw [←table_eq _ (by decide) (by decide)]
  decide +kernel

theorem five_hundred : a 500 ≤ 2^30 := by
  rw [←table_eq _ (by decide) (by decide)]
  decide +kernel

theorem prime_floor : 2^23 ≤ a 500 := by
  rw [←table_eq _ (by decide) (by decide)]
  decide +kernel

private theorem cap_from_table {x y B : ℕ} (hs : 0<y ∧ y≤2500000 ∧ 0<x*y ∧ x*y≤2500000 ∧
    table5 (x*y) / table5 y ≤ B) : mult x y ≤ B := by
  obtain ⟨hy,hy',hxy,hxy',hs⟩ := hs
  rw [table_eq _ hxy hxy',table_eq _ hy hy'] at hs
  exact hs

theorem cap_binary (h : 2^(i+1)<500) : mult 2 (2^i)≤2^6 := by
  have hi : i≤7 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 9≤ i+1 by omega)
    omega
  interval_cases i <;> exact cap_from_table (by decide +kernel)

theorem cap_three_five (hp : p=3 ∨ p=5) (h : p^(i+1)<500) : mult p (p^i)≤2^10 := by
  have hi : i≤4 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (show 0<p by omega) (show 6≤ i+1 by omega)
    have := Nat.pow_le_pow_left (show 3≤p by omega) 6
    omega
  rcases hp with rfl|rfl <;> interval_cases i <;> first
    | exfalso; exact (by decide : ¬ _) h
    | exact cap_from_table (by decide +kernel)

theorem cap_seven (h : 7^(i+1)<500) : mult 7 (7^i)≤2^16 := by
  have hi : i≤2 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0<7) (show 4≤ i+1 by omega)
    omega
  interval_cases i <;> exact cap_from_table (by decide +kernel)

theorem cap_mid (hp : p.Prime) (hl : 9≤p) (hu : p<27)
    (h : p^(i+1)<1000) : mult p (p^i)≤2^23 := by
  have hh : p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 := by
    interval_cases p <;> first | omega | exact False.elim ((by decide : ¬ _) hp)
  have hi : i≤1 := by
    by_contra! h'
    have := Nat.pow_le_pow_right hp.pos (show 3≤ i+1 by omega)
    have := Nat.pow_le_pow_left (show 11≤p by omega) 3
    omega
  rcases hh with rfl|rfl|rfl|rfl|rfl <;> interval_cases i <;> exact cap_from_table (by decide +kernel)

end A211384Jump17
#print axioms A211384Jump17.seed_three
#print axioms A211384Jump17.cap_binary
#print axioms A211384Jump17.cap_three_five
#print axioms A211384Jump17.cap_seven
#print axioms A211384Jump17.cap_mid
