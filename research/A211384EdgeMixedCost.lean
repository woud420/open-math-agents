import A211384EdgeJumpSum

/-!
# Combining distinct dilations in a single growth interval

Each pair (k,t) forces a jump on (k(t−1),kt]. Provided the intervals
do not overlap, different choices of k give an additive bound. Common
divisors can vary among pairs as long as each is large enough.
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {t m n b x : ℕ}

def start (p : ℕ × ℕ) := p.1*(p.2-1)
def finish (p : ℕ × ℕ) := p.1*p.2

def DisjointSteps (P : Finset (ℕ × ℕ)) :=
  ∀ p∈P, ∀ q∈P, p≠q → finish p ≤ start q ∨ finish q ≤ start p

def Eligible (m x n b : ℕ) (p : ℕ × ℕ) :=
  2 ≤ p.1 ∧ p.2.Prime ∧ m < p.2 ∧ x ≤ start p ∧ finish p ≤ n ∧
    ∃ c, b≤c ∧ c∣a (start p) ∧ c∣a (finish p-1)

theorem mixed_sum (hm : 2≤ m) (hx : x≤n) (P : Finset (ℕ × ℕ))
    (hD : DisjointSteps P) (hP : ∀ p∈P, Eligible m x n b p)
    (hu : a n≤b*a m) :
    a x+(∑ p∈P, (a p.2+1)) ≤ a n := by
  induction P using Finset.strongInductionOn generalizing n with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with hh | hh
    · subst P;simpa using increasing.monotone hx
    obtain ⟨p,hp,hmax⟩ := P.exists_max_image finish hh
    obtain ⟨hk,ht,hl,hi,hj,c,hc,h₁,h₂⟩ := hP p hp
    have h₀ := increasing.monotone (show start p≤n from le_trans
      (Nat.mul_le_mul_left p.1 (Nat.sub_le p.2 1)) hj)
    have h₃ := ih (P.erase p) (erase_ssubset hp) (n:=start p) hi
      (fun y hy z hz => hD y (mem_of_mem_erase hy) z (mem_of_mem_erase hz)) (by
        intro q hq
        obtain ⟨hne,hq'⟩ := mem_erase.mp hq
        obtain ⟨hk,ht,hl,hi,_,hc⟩ := hP q hq'
        refine ⟨hk,ht,hl,hi,?_,hc⟩
        apply (hD q hq' p hp hne).resolve_right
        have h₄ : start q<finish q := Nat.mul_lt_mul_of_pos_left
          (Nat.sub_lt ht.pos (by decide)) (by omega)
        exact not_le.mpr (h₄.trans_le (hmax q hq'))) (h₀.trans hu)
    have h₄ := increasing.monotone hj
    have h₅ := Nat.le_of_mul_le_mul_right (show mult p.1 p.2*a p.2≤c*a p.2 by
      rw [←mult_eq]
      exact (h₄.trans hu).trans (Nat.mul_le_mul hc (increasing.monotone hl.le))) (pos _ ht.pos)
    have h₆ : a (start p)+a p.2<a (finish p) := (arb_jump hk (by omega) ht h₁ h₂ h₅).2
    rw [←sum_erase_add _ _ hp]
    omega

theorem mixed_count (hm : 2≤ m) (hx : x≤n) (P : Finset (ℕ × ℕ))
    (hD : DisjointSteps P) (hP : ∀ p∈P, Eligible m x n b p) :
    b*a m < a n ∨ a x+P.card*(a m+2) ≤ a n := by
  rcases lt_or_ge (b*a m) (a n) with h|h
  · exact .inl h
  right
  apply le_trans _ (mixed_sum hm hx P hD hP h)
  apply Nat.add_le_add_left
  rw [show P.card*(a m+2)=∑ _∈P,(a m+2) by simp]
  apply sum_le_sum
  intro t ht
  have := increasing (hP t ht).2.2.1
  omega

theorem mixed_half (hm : 13≤ m) (ha : a (2*m)=2*a (2*m-1)+1)
    (hw : mult 2 (2*m-1)=3) (P : Finset (ℕ × ℕ))
    (hD : DisjointSteps P) (hP : ∀ p∈P, Eligible m (2*m) (4*m-2) b p) :
    2*b<3*mult 2 m ∨ 2*P.card< mult 2 m := by
  have h₁ : 2*a (4*m-2)<3*mult 2 m*a m := by
    rw [show 4*m-2=2*(2*m-1) by omega,mult_eq 2 (2*m-1),hw,mul_assoc,←mult_eq]
    omega
  rcases mixed_count (by omega : 2≤ m) (by omega) P hD hP with h|h
  · left
    apply Nat.lt_of_mul_lt_mul_right (show 2*b*a m<3*mult 2 m*a m from ?_)
    rw [mul_assoc 2]
    omega
  rw [mult_eq 2 m,mul_add] at h
  right
  apply Nat.lt_of_mul_lt_mul_right (show 2*P.card*a m< mult 2 m*a m from ?_)
  rw [mul_assoc 2]
  rw [mul_assoc 3] at h₁
  omega

#print axioms mixed_sum
#print axioms mixed_count
#print axioms mixed_half
end A211384Edge
