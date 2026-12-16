import A211384MidShare

/-!
# A tripling lower bound from seven divisors
-/
namespace A211384Short.Mid
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {p q r w u v i j k m n x y z N B C G H : ℕ}

private def block (t : ℕ) : List ℕ → ℕ
  | [] => readTerm t
  | x::xs => (readTerm x).lcm (block t xs)

private theorem block_dvd {t : ℕ} (ht : 0<t) (hu : t≤5000000) {xs : List ℕ}
    (hc : ∀ i ∈ xs, 0< i ∧ i ≤ 5000000 ∧ i∣3*t)
    (hb : 0<block t xs) : block t xs ∣ a (3*t) := by
  induction xs with
  | nil =>
    rw [block] at hb ⊢
    rw [readTerm_eq ht hu hb.ne']
    exact term_dvd (dvd_mul_left ..)
  | cons x xs ih =>
    rw [block] at hb ⊢
    have hx : readTerm x≠0 := by intro h;rw [h,Nat.lcm_zero_left] at hb;omega
    have hx' : 0<block t xs := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,Nat.lcm_zero_right] at hb
      omega
    obtain ⟨h₁,h₂,h₃⟩ := hc x (by simp)
    rw [readTerm_eq h₁ h₂ hx]
    exact Nat.lcm_dvd (term_dvd h₃) (ih (fun i hi => hc i (List.mem_cons_of_mem _ hi)) hx')

private theorem beyond (ht : 0<x) (hu : x≤5000000) {xs : List ℕ}
    (hc : ∀ i ∈ xs, 0< i ∧ i ≤ 5000000 ∧ i∣3*x)
    (hb : 2^B*readTerm x<block x xs) : 2^B < mult 3 x := by
  have hd : readTerm x≠0 := by
    intro hz
    have h : block x xs=0 := by
      clear hc hb
      induction xs with
      | nil => exact hz
      | cons i xs ih => rw [block,ih,Nat.lcm_zero_right]
    omega
  apply Nat.lt_of_mul_lt_mul_right (a:=a x)
  rw [←mult_eq,←readTerm_eq ht hu hd]
  exact hb.trans_le (Nat.le_of_dvd (pos _ (by omega)) (block_dvd ht hu hc (by omega)))


set_option maxHeartbeats 90000000 in
theorem large_three : 2^1409 < mult 3 4934930 :=
  beyond (xs:=[2960958,2114970,1345890,1138830,870870,510510])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end A211384Short.Mid
#print axioms A211384Short.Mid.large_three
