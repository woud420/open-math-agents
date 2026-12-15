import A211384EdgeMixedCost

/-!
# Arbitrary gaps force a quotient increase

Take s<t and two indices in [ks,kt] whose common term divisor b
exceeds Qₖ(t) times a(t)−a(s). Equality suffices if the pair covers only
part of the interval. The conclusion applies to composite t as well.
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000

variable {k t s i j b m n : ℕ}

theorem gain_of_gap (hk : 2≤k) (hst : s<t)
    (hg : a (k*s)+mult k t*(a t-a s)<a (k*t)) :
    mult k s< mult k t ∧ a (k*s)+a t<a (k*t) := by
  have h₀ := increasing hst
  have h₁ := Nat.sub_add_cancel h₀.le
  have h₂ : mult k t*(a t-a s)+mult k t*a s=a (k*t) := by
    rw [←mul_add,h₁,←mult_eq]
  have h₃ : mult k s< mult k t := by
    apply Nat.lt_of_mul_lt_mul_right (show mult k s*a s< mult k t*a s from ?_)
    rw [←mult_eq]
    omega
  have h₄ := Nat.mul_le_mul_right (a s) (show mult k s+1≤ mult k t by omega)
  rw [add_mul,one_mul,←mult_eq] at h₄
  have h₅ := Nat.mul_le_mul_right (a t-a s)
    (hk.trans (mult_lower (show 0<t by omega) k))
  exact ⟨h₃,by omega⟩

theorem gain_of_pair (hk : 2≤k) (hst : s<t)
    (h₁ : k*s≤ i) (h₂ : i < j) (h₃ : j≤k*t)
    (hi : b∣a i) (hj : b∣a j) (h₄ : mult k t*(a t-a s)≤b)
    (h₅ : k*s< i ∨ j<k*t ∨ mult k t*(a t-a s)<b) :
    mult k s< mult k t ∧ a (k*s)+a t<a (k*t) := by
  have h₆ := increasing h₂
  have h₇ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₆) (Nat.dvd_sub hj hi)
  have h₈ := increasing.monotone h₁
  have h₉ := increasing.monotone h₃
  apply gain_of_gap hk hst
  rcases h₅ with h|h|h
  · have := increasing h;omega
  · have := increasing h;omega
  omega

def Jumping (p : ℕ × ℕ) : Prop :=
  2 ≤ p.1 ∧ 3 ≤ p.2 ∧ p.2.Prime ∧
   ∃ i j b, start p ≤ i ∧ i < j ∧ j ≤ finish p ∧ b∣a i ∧ b∣a j ∧
    mult p.1 p.2 ≤ b ∧ (start p < i ∨ j < finish p ∨ mult p.1 p.2 < b)

theorem gain_of_jumping {p : ℕ × ℕ} (h : Jumping p) :
    mult p.1 (p.2-1)< mult p.1 p.2 ∧
      a (start p)+a p.2 < a (finish p) := by
  obtain ⟨hk,ht,hp,i,j,b,h₁,h₂,h₃,hi,hj,h₄,h₅⟩ := h
  have h₆ := OMA.A211384.prime_increment p.2 ht hp
  have h₇ : mult p.1 p.2*(a p.2-a (p.2-1))=mult p.1 p.2 := by rw [h₆];simp
  exact gain_of_pair (k:=p.1) (s:=p.2-1) (t:=p.2) hk (by omega)
    h₁ h₂ h₃ hi hj (h₇.trans_le h₄) (by rw [h₇];exact h₅)

theorem range_sum (hm : m≤n) (P : Finset (ℕ × ℕ))
    (hD : DisjointSteps P) (hP : ∀ p∈P, m≤ start p ∧ finish p≤n ∧ Jumping p) :
    a m+(∑ p∈P, (a p.2+1)) ≤ a n := by
  induction P using Finset.strongInductionOn generalizing n with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with hh | hh
    · subst P;simpa using increasing.monotone hm
    obtain ⟨p,hp,hmax⟩ := P.exists_max_image finish hh
    obtain ⟨hi,hj,hjump⟩ := hP p hp
    have h₃ := ih (P.erase p) (erase_ssubset hp) (n:=start p) hi
      (fun y hy z hz => hD y (mem_of_mem_erase hy) z (mem_of_mem_erase hz)) (by
        intro q hq
        obtain ⟨hne,hq'⟩ := mem_erase.mp hq
        obtain ⟨hi,_,hc⟩ := hP q hq'
        refine ⟨hi,?_,hc⟩
        apply (hD q hq' p hp hne).resolve_right
        have h₄ : start q<finish q := Nat.mul_lt_mul_of_pos_left
          (Nat.sub_lt hc.2.2.1.pos (by decide)) (lt_of_lt_of_le (by decide) hc.1)
        exact not_le.mpr (h₄.trans_le (hmax q hq')))
    have h₄ := increasing.monotone hj
    have h₆ := (gain_of_jumping hjump).2
    rw [←sum_erase_add _ _ hp]
    omega

#print axioms gain_of_pair
#print axioms range_sum
end A211384Edge
