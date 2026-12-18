import A211384Track21InteriorWideUpper
import A211384DropCarry

/-!
# Extending one growth cap beyond the term table

For a complete list of prime factors the lcm of the corresponding
cofactor terms bounds the increment in the greedy recurrence.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}

open A211384GreedyTable A211384GreedyTable.Fifth A211384Bit19
set_option exponentiation.threshold 5000
set_option maxHeartbeats 20000000

private theorem prime_list {xs : List ℕ} (hp : p.Prime)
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

private theorem cofactor_joint {xs : List ℕ} (hx : ∀ i∈xs, 0< i ∧ i≤5000000 ∧ 0<readTerm i)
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

private def edgeCheck (i : ℕ) (ps : List ℕ) : Bool :=
  let xs := ps.map (i/·)
  decide (i=ps.prod ∧ (∀ p∈ps, p≤5000000 ∧ prime p=true) ∧
    (∀ x∈xs, 0< x ∧ x≤5000000 ∧ 0<readTerm x) ∧ 0<jointRead xs ∧ jointRead xs≤2^2000)

private theorem edgeCheck_sound {ps : List ℕ} (hi : 3≤ i) (hc : edgeCheck i ps=true) :
    a i-a (i-1) ≤ 2^2000 := by
  unfold edgeCheck at hc
  rw [decide_eq_true_eq] at hc
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hc
  apply (greedy i hi).trans
  refine (Nat.le_of_dvd h₃ (A211384Drop.from_cofactors (by omega : 0< i) ?_)).trans h₄
  intro r hr
  have h₅ := Nat.dvd_of_mem_primeFactors hr
  rw [h₀] at h₅
  exact cofactor_joint h₂ (List.mem_map.mpr
    ⟨r,prime_list (Nat.prime_of_mem_primeFactors hr) (fun v hv => (prime_iff (h₁ v hv).1).mp (h₁ v hv).2) h₅,rfl⟩)

private theorem ten_edges (hi : 5000000< i) (hu : i≤5000010) :
    a i-a (i-1) ≤ 2^2000 := by
  interval_cases i
  · exact edgeCheck_sound (ps:=[3,47,35461]) (by decide) (by decide +kernel)
  · exact edgeCheck_sound (ps:=[2,7,19,18797]) (by decide) (by decide +kernel)
  · exact edgeCheck_sound (ps:=[83,107,563]) (by decide) (by decide +kernel)
  · exact edgeCheck_sound (ps:=[2,2,3,3,138889]) (by decide) (by decide +kernel)
  · exact edgeCheck_sound (ps:=[5,101,9901]) (by decide) (by decide +kernel)
  · exact edgeCheck_sound (ps:=[2,11,17,29,461]) (by decide) (by decide +kernel)
  · exact edgeCheck_sound (ps:=[3,179,9311]) (by decide) (by decide +kernel)
  · exact edgeCheck_sound (ps:=[2,2,2,13,131,367]) (by decide) (by decide +kernel)
  · exact edgeCheck_sound (ps:=[7,7,67,1523]) (by decide) (by decide +kernel)
  · exact edgeCheck_sound (ps:=[2,3,5,166667]) (by decide) (by decide +kernel)

private theorem edges_grow (x i H : ℕ) (hu : ∀ y : ℕ, x<y → y≤x+i → a y-a (y-1)≤H) :
    a (x+i)≤a x+i*H := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h₀ := ih (fun y hy hy' => hu y hy (by omega))
    have h₁ := hu (x+i.succ) (by omega) le_rfl
    rw [show x+i.succ-1=x+i by omega] at h₁
    rw [Nat.succ_eq_add_one] at h₁
    rw [Nat.succ_mul]
    omega

private theorem ten_edge_sum : a 5000010≤a 5000000+10*2^2000 :=
  edges_grow 5000000 10 (2^2000) (fun _ hi hu => ten_edges hi hu)

theorem ten_extra (hs : 1875500≤t) :
    a 5000010≤2^840*a t := by
  have h₁ : 0<readTerm 5000000 ∧ 0<readTerm 1875500 ∧
      readTerm 5000000+10*2^2000≤2^840*readTerm 1875500 := by decide +kernel
  rw [readTerm_eq (by decide) (by decide) h₁.1.ne',
    readTerm_eq (by decide) (by decide) h₁.2.1.ne'] at h₁
  exact ten_edge_sum.trans (h₁.2.2.trans (Nat.mul_le_mul_left _ (increasing.monotone hs)))

end A211384Track20
#print axioms A211384Track20.ten_extra
