import A211384EdgeJumpRange

/-!
# A product inequality for disjoint forced jumps

Each jump at (k,t) contributes the factor Qₖ(t)/(Qₖ(t)−1).
The factors multiply over disjoint intervals, even with different
values of k. No primality, edge, or minimality condition is needed
once the increases are given.
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000

variable {m n b : ℕ}

theorem one_product {p : ℕ × ℕ} (_hp : 1<p.2)
    (hu : mult p.1 (p.2-1)< mult p.1 p.2) (hb : mult p.1 p.2≤b) :
    b*a (start p)≤(b-1)*a (finish p) := by
  have h₁ : b * mult p.1 (p.2-1) ≤ (b-1)*mult p.1 p.2 := by
    have h₂ := Nat.mul_le_mul_left b (show mult p.1 (p.2-1)+1≤ mult p.1 p.2 by omega)
    rw [mul_add,mul_one] at h₂
    rw [Nat.sub_mul,one_mul]
    omega
  have h₂ := Nat.mul_le_mul h₁ (increasing.monotone (Nat.sub_le p.2 1))
  rw [mul_assoc,mul_assoc,←mult_eq,←mult_eq] at h₂
  exact h₂

theorem mixed_product (hm : m≤n) (P : Finset (ℕ × ℕ)) (B : ℕ × ℕ → ℕ)
    (hD : DisjointSteps P)
    (hP : ∀ p∈P, m≤ start p ∧ finish p≤n ∧ 0<p.1 ∧ 1<p.2 ∧
      mult p.1 (p.2-1)< mult p.1 p.2 ∧ mult p.1 p.2 ≤ B p) :
    (∏ p∈P, B p)*a m ≤ (∏ p∈P, (B p-1))*a n := by
  induction P using Finset.strongInductionOn generalizing n with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with hh | hh
    · subst P;simpa using increasing.monotone hm
    obtain ⟨p,hp,hmax⟩ := P.exists_max_image finish hh
    obtain ⟨hi,hj,hk,ht,hjump,hb⟩ := hP p hp
    have h₃ := ih (P.erase p) (erase_ssubset hp) (n:=start p) hi
      (fun y hy z hz => hD y (mem_of_mem_erase hy) z (mem_of_mem_erase hz)) (by
        intro q hq
        obtain ⟨hne,hq'⟩ := mem_erase.mp hq
        obtain ⟨hi,_,hc⟩ := hP q hq'
        refine ⟨hi,?_,hc⟩
        apply (hD q hq' p hp hne).resolve_right
        have h₄ : start q<finish q := Nat.mul_lt_mul_of_pos_left
          (Nat.sub_lt (lt_trans (by decide : 0<1) hc.2.1) (by decide)) hc.1
        exact not_le.mpr (h₄.trans_le (hmax q hq')))
    have h₄ := increasing.monotone hj
    have h₅ := (one_product ht hjump hb).trans (Nat.mul_le_mul_left _ h₄)
    rw [←prod_erase_mul _ B hp,←prod_erase_mul _ (fun p => B p-1) hp]
    rw [mul_right_comm _ (B p),mul_assoc _ (B p-1)]
    apply le_trans (Nat.mul_le_mul_right (B p) h₃)
    rw [mul_assoc,mul_comm (a (start p))]
    exact Nat.mul_le_mul_left _ h₅

theorem mixed_power (hm : m≤n) (P : Finset (ℕ × ℕ))
    (hD : DisjointSteps P) (hP : ∀ p∈P, m≤ start p ∧ finish p≤n ∧
      Jumping p ∧ mult p.1 p.2≤b) :
    b^P.card*a m ≤ (b-1)^P.card*a n := by
  simpa using mixed_product hm P (fun _ => b) hD (by
    intro p hp
    obtain ⟨hi,hj,hk,hb⟩ := hP p hp
    have := hk.1
    have := hk.2.1
    exact ⟨hi,hj,by omega,by omega,(gain_of_jumping hk).1,hb⟩)

#print axioms mixed_product
#print axioms mixed_power
end A211384Edge
