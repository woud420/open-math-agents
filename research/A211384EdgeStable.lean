import A211384EdgeShortPrime

/-!
# Local constancy of two quotient sequences at interior primes
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

variable {m r s t N : ℕ}

theorem pre_six (hm : 13≤ m) (ha : a (2*m)=2*a (2*m-1)+1)
    (hw : mult 2 (2*m-1)=3) (ht : mult 2 m=7)
    (hn : 4*m-2<N) (he : ¬Earlier N)
    (hs : s.Prime) (hp : t.Prime) (hl : m<s) (hu : s<t) (hb : 3*t≤4*m-2) :
    mult 2 (t-1)=6 ∧ mult 2 t=6 ∧
      7 ≤ mult 3 (t-1) ∧ mult 3 (t-1)≤8 ∧ mult 3 t=8 := by
  obtain ⟨h₀,h₁,_,h₂,_⟩ := six_at_prime hm ha hw ht hn he hs hl (by omega)
  obtain ⟨h₃,_,h₄,h₅,h₆⟩ := six_at_prime hm ha hw ht hn he hp (by omega) hb
  have h₇ := increasing (show 2*(t-1)<2*t by omega)
  have h₈ := increasing.monotone (show 2*s≤2*(t-1) by omega)
  have h₉ := increasing (show 3*(t-1)<3*t by omega)
  have h₁₀ := increasing.monotone (show 3*s≤3*(t-1) by omega)
  have h₁₁ := increasing.monotone (show s≤t-1 by omega)
  have h₁₂ := OMA.A211384.prime_increment t (by omega) hp
  have h₁₃ := increasing.id_le (t-1)
  rw [mult_eq 2 t,h₃] at h₇
  rw [mult_eq 2 s,h₀] at h₈
  have h₁₄ := Nat.mul_le_mul_right (a s) h₂
  have h₁₅ := Nat.mul_le_mul_right (a t) h₆
  rw [←mult_eq] at h₁₄ h₁₅
  have h₁₆ : mult 2 (t-1)=6 := by
    by_contra! hh
    rcases (show mult 2 (t-1)≤5 ∨ 7 ≤ mult 2 (t-1) by omega) with h|h
    · have hh' := Nat.mul_le_mul_right (a (t-1)) h
      rw [←mult_eq] at hh'
      omega
    have hh' := Nat.mul_le_mul_right (a (t-1)) h
    rw [←mult_eq] at hh'
    omega
  have h₁₇ : 7 ≤ mult 3 (t-1) := by
    by_contra! h
    have hh := Nat.mul_le_mul_right (a (t-1)) (show mult 3 (t-1)≤6 by omega)
    rw [←mult_eq] at hh
    omega
  have h₁₈ : mult 3 (t-1)≤8 := by
    by_contra! h
    have hh := Nat.mul_le_mul_right (a (t-1)) (show 9 ≤ mult 3 (t-1) by omega)
    rw [←mult_eq] at hh
    omega
  refine ⟨h₁₆,h₃,h₁₇,h₁₈,?_⟩
  by_contra! h
  have h₁₉ : mult 3 t=7 := by omega
  have h₂₀ := (show 4∣a 3 by decide).trans (term_dvd (dvd_mul_right 3 t))
  have h₂₁ := (show 4∣a 3 by decide).trans (term_dvd (dvd_mul_right 3 (t-1)))
  rw [mult_eq 3 t,h₁₉] at h₂₀
  rw [mult_eq 3 (t-1)] at h₂₁
  rw [mult_eq 3 t,h₁₉,mult_eq 3 (t-1)] at h₉
  rcases (show mult 3 (t-1)=7 ∨ mult 3 (t-1)=8 by omega) with hv|hv <;>
    rw [hv] at h₂₁ h₉ <;> omega

theorem stable_prime (hm : 13≤ m) (ha : a (2*m)=2*a (2*m-1)+1)
    (hw : mult 2 (2*m-1)=3) (ht : mult 2 m=7)
    (hn : 4*m-2<N) (he : ¬Earlier N)
    (hr : r.Prime) (hs : s.Prime) (hp : t.Prime)
    (hl : m<r) (hj : r<s) (hu : s<t) (hb : 3*t≤4*m-2) :
    mult 2 (t-1)=6 ∧ mult 2 t=6 ∧ mult 3 (t-1)=8 ∧ mult 3 t=8 := by
  obtain ⟨h₀,h₁,_,h₂,h₃⟩ := pre_six hm ha hw ht hn he hs hp (by omega) hu hb
  have h₄ := (pre_six hm ha hw ht hn he hr hs hl hj (by omega)).2.2.2.2
  have h₅ := (six_at_prime hm ha hw ht hn he hs (by omega) (by omega)).2.1
  have h₆ := (six_at_prime hm ha hw ht hn he hp (by omega) hb).2.2.1
  have h₇ := increasing.monotone (show 3*s≤3*(t-1) by omega)
  have h₈ := increasing (show t-1<t by omega)
  rw [mult_eq 3 s,h₄] at h₇
  refine ⟨h₀,h₁,?_,h₃⟩
  by_contra! h
  have h₉ := Nat.mul_le_mul_right (a (t-1)) (show mult 3 (t-1)≤7 by omega)
  rw [←mult_eq] at h₉
  omega

end A211384Edge
#print axioms A211384Edge.pre_six
#print axioms A211384Edge.stable_prime
