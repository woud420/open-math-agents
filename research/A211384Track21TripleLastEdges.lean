import A211384Track21TripleSquare

/-!
# Greedy jumps at the last four binary witnesses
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


open A211384GreedyTable
set_option exponentiation.threshold 5000
set_option maxHeartbeats 250000000

private theorem last_prime_list {xs : List ℕ} (hp : p.Prime)
    (hx : ∀ r∈xs, Nat.Prime r) (hd : p∣xs.prod) : p∈xs := by
  induction xs with
  | nil => exact False.elim (hp.not_dvd_one hd)
  | cons r xs ih =>
    have hr := hx r (by simp)
    rw [List.prod_cons] at hd
    rw [List.mem_cons]
    rcases hp.dvd_mul.mp hd with h|h
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hp hr).mp h)
    exact .inr (ih (fun x h => hx x (by simp [h])) h)

private theorem last_cofactor_joint {xs : List ℕ} (hx : ∀ i∈xs, 0< i ∧ i≤5000000 ∧ 0<readTerm i)
    (hi : i∈xs) : a i∣jointRead xs := by
  induction xs with
  | nil => simp at hi
  | cons r xs ih =>
    rw [jointRead]
    obtain ⟨h₀,h₁,h₂⟩ := hx r (by simp)
    rw [readTerm_eq h₀ h₁ h₂.ne']
    rcases List.mem_cons.mp hi with rfl|hi
    · exact Nat.dvd_lcm_left ..
    exact (ih (fun x h => hx x (by simp [h])) hi).trans (Nat.dvd_lcm_right ..)

private def lastEdgeCheck (i : ℕ) (ps : List ℕ) : Bool :=
  let xs := ps.map (i/·)
  decide (i=ps.prod ∧ (∀ p∈ps, p≤5000000 ∧ prime p=true) ∧
    (∀ x∈xs, 0< x ∧ x≤5000000 ∧ 0<readTerm x) ∧ 0<jointRead xs ∧ jointRead xs≤2^2100)

private theorem lastEdgeCheck_sound {ps : List ℕ} (hi : 3≤ i) (hc : lastEdgeCheck i ps=true) :
    a i-a (i-1) ≤ 2^2100 := by
  unfold lastEdgeCheck at hc
  rw [decide_eq_true_eq] at hc
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hc
  apply (greedy i hi).trans
  refine (Nat.le_of_dvd h₃ (A211384Drop.from_cofactors (by omega : 0< i) ?_)).trans h₄
  intro r hr
  have h₅ := Nat.dvd_of_mem_primeFactors hr
  rw [h₀] at h₅
  exact last_cofactor_joint h₂ (List.mem_map.mpr
    ⟨r,last_prime_list (Nat.prime_of_mem_primeFactors hr) (fun v hv => (prime_iff (h₁ v hv).1).mp (h₁ v hv).2) h₅,rfl⟩)


theorem last_edges :
    a 7524992≤a (3*2508330)+2^2101 ∧
    a 5882456≤a (3*1960818)+2^2101 ∧
    a 5106784≤a (3*1702261)+2^2101 ∧
    a 9636056≤a (3*3212018)+2^2101 := by
  refine ⟨?_,?_,?_,?_⟩
  · have h₁ := lastEdgeCheck_sound (ps:=[839,8969]) (by decide : 3≤7524991) (by decide +kernel)
    have h₂ := lastEdgeCheck_sound (ps:=[2,2,2,2,2,2,2,58789]) (by decide : 3≤7524992) (by decide +kernel)
    rw [show 7524992-1=7524991 by decide] at h₂
    rw [show 7524991-1=7524990 by decide] at h₁
    rw [show 3*2508330=7524990 by decide]
    omega
  · have h₁ := lastEdgeCheck_sound (ps:=[5,89,13219]) (by decide : 3≤5882455) (by decide +kernel)
    have h₂ := lastEdgeCheck_sound (ps:=[2,2,2,735307]) (by decide : 3≤5882456) (by decide +kernel)
    rw [show 5882456-1=5882455 by decide] at h₂
    rw [show 5882455-1=5882454 by decide] at h₁
    rw [show 3*1960818=5882454 by decide]
    omega
  · have h₂ := lastEdgeCheck_sound (ps:=[2,2,2,2,2,29,5503]) (by decide : 3≤5106784) (by decide +kernel)
    rw [show 5106784-1=5106783 by decide] at h₂
    rw [show 3*1702261=5106783 by decide]
    omega
  have h₁ := lastEdgeCheck_sound (ps:=[5,11,13,13477]) (by decide : 3≤9636055) (by decide +kernel)
  have h₂ := lastEdgeCheck_sound (ps:=[2,2,2,1204507]) (by decide : 3≤9636056) (by decide +kernel)
  rw [show 9636056-1=9636055 by decide] at h₂
  rw [show 9636055-1=9636054 by decide] at h₁
  rw [show 3*3212018=9636054 by decide]
  omega

theorem previous_large : 2^2047≤a 5106783 := by
  apply le_trans _ (increasing.monotone (by decide : 5000000≤5106783))
  rw [←readTerm_eq (by decide) (by decide) (by decide +kernel)]
  decide +kernel

end A211384Track20
#print axioms A211384Track20.last_edges
#print axioms A211384Track20.previous_large
