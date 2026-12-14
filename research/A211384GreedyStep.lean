import A211384GreedyMirror

/-!
# Strictly smaller composite unit steps

The criterion can be checked using the proper-divisor lcms at d
and d+1. At least one index is even and both are past 25.
-/

namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

def Bad (n : ℕ) : Prop := 1<n ∧ ¬n.Prime ∧ n≠10 ∧ n≠25 ∧ a n=a (n-1)+1

def Earlier (n : ℕ) : Prop := ∃ i < n, Bad i

def M (i : ℕ) := i.properDivisors.lcm a

theorem greedy (i : ℕ) (hi : 3≤ i) :
    a i-a (i-1)≤M i := by
  have h := recurrence i hi
  change a i=(a (i-1)/M i+1)*M i at h
  rw [h,add_mul,one_mul]
  have := Nat.div_mul_le_self (a (i-1)) (M i)
  omega

theorem earlier_even {i n : ℕ} (hi : 26≤ i) (hl : i < n) (he : 2∣ i)
    (hu : a i=a (i-1)+1) : Earlier n := by
  exact ⟨i,hl,by omega,fun h => ((Nat.dvd_prime h).mp he).elim (by omega) (by omega),
    by omega,by omega,hu⟩

theorem both {n d : ℕ} (hd : 26≤d) (hl : d+1<n)
    (h : a d=a (d-1)+1) (h' : a (d+1)=a d+1) : Earlier n := by
  by_cases h₂ : 2∣d
  · exact earlier_even hd (by omega) h₂ h
  exact earlier_even (i:=d+1) (by omega) hl (by omega) (by simpa using h')

theorem neighbor {n d k : ℕ} (hn : Bad n) (hd : 26≤d) (hl : d+1<n)
    (ha : d∣n) (hb : a (n-1)=(a (d-1)).lcm (a (d+1))*k) :
    (Earlier n ∧ a n=(a d)^2) ∨
      a d+(a (d-1)).gcd (a (d+1)) ≤ k*(a d-a (d-1))*(a (d+1)-a d) := by
  have h₀ := increasing (show d-1<d by omega)
  have h₁ : a d<a (d+1) := increasing (Nat.lt_succ_self d)
  rcases mirror hn.2.2.2.2 (Nat.sub_pos_of_lt h₀) (Nat.sub_pos_of_lt h₁)
    (Nat.add_sub_of_le h₀.le).symm (Nat.add_sub_of_le h₁.le).symm
    (term_dvd ha) hb (pos _ (by omega)) with ⟨h,h',hs⟩|h
  · exact .inl ⟨both hd hl (by omega) (by omega),hs⟩
  exact .inr h

theorem descent {n d : ℕ} (hn : Bad n) (hd : 26≤d) (hl : d+1<n)
    (ha : d∣n) (hb : d-1∣n-1) (hc : d+1∣n-1)
    (h : a (n-1)*M d*M (d+1) <
      (a d+(a (d-1)).gcd (a (d+1)))*(a (d-1)).lcm (a (d+1))) :
    Earlier n := by
  obtain ⟨k,hk⟩ := Nat.lcm_dvd (term_dvd hb) (term_dvd hc)
  rcases neighbor hn hd hl ha hk with h'|h'
  · exact h'.1
  have h₂ := greedy (d+1) (by omega)
  rw [Nat.add_sub_cancel] at h₂
  have h₁ := h'.trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left k (greedy d (by omega))) h₂)
  exfalso
  apply h.not_ge
  rw [hk]
  exact (Nat.mul_le_mul_right _ h₁).trans_eq (by ring)

#print axioms descent
end A211384Greedy
