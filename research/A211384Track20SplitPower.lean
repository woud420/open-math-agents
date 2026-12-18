import A211384Track20Subperiod

/-!
# A prime power in a product of two neighbours and a prime power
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
variable {j e L W : ℕ}

theorem neighbours (hq : q.Prime) (hw : 1<W)
    (hd : q^e∣(W+1)*(W-1)) :
    q^e∣2*(W+1) ∨ q^e∣2*(W-1) := by
  by_cases h : q∣W-1
  · by_cases h' : q∣W+1
    · have h₂ := Nat.dvd_sub h' h
      rw [show W+1-(W-1)=2 by omega] at h₂
      have h₃ := ((Nat.dvd_prime Nat.prime_two).mp h₂).resolve_left hq.ne_one
      subst q
      by_cases he : e=0
      · simp [he]
      obtain ⟨b,hb⟩ := h
      obtain ⟨c,hc⟩ := h'
      have aux {x y : ℕ} (hx : ¬2∣x) (ht : 2^e∣(2*x)*y) : 2^e∣2*y := by
        rw [mul_right_comm] at ht
        exact (Nat.prime_two.coprime_pow_of_not_dvd hx).symm.dvd_of_dvd_mul_right ht
      rcases (show ¬2∣b ∨ ¬2∣c by omega) with h₄|h₄
      · exact .inl (aux h₄ (by rwa [←hb,mul_comm (W-1)]))
      exact .inr (aux h₄ (by rwa [←hc]))
    exact .inr (dvd_mul_of_dvd_right
      ((hq.coprime_pow_of_not_dvd h').symm.dvd_of_dvd_mul_left hd) _)
  exact .inl (dvd_mul_of_dvd_right
    ((hq.coprime_pow_of_not_dvd h).symm.dvd_of_dvd_mul_right hd) _)

theorem neighbours_bound (hq : q.Prime) (hw : 1<W)
    (hd : q^e∣(W+1)*(W-1)) :
    q^e≤W+1 ∨ (q=2 ∧ q^e≤2*(W+1)) := by
  have hh : q^e≤2*(W+1) := by
    rcases neighbours hq hw hd with h|h <;>
      exact (Nat.le_of_dvd (by omega) h).trans (by omega)
  by_cases h : q=2
  · exact .inr ⟨h,hh⟩
  have hc := (hq.coprime_pow_of_not_dvd (show ¬q∣2 by
    intro hh
    exact ((Nat.dvd_prime Nat.prime_two).mp hh).elim hq.ne_one h) (m:=e)).symm
  left
  rcases neighbours hq hw hd with h|h <;>
    exact (Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_left h)).trans (by omega)

end A211384Track20
#print axioms A211384Track20.neighbours
#print axioms A211384Track20.neighbours_bound
