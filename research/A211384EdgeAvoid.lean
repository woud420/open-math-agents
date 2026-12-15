import A211384EdgeStable
import A211384EdgeThreePrimes

/-!
# The term at 3t−1 in the quotient-seven case

For a prime t preceded by two primes in the interior of the interval,
a(3t−1) differs from 8a(t−1) by either three or six. Thus a(3t−1)
is never divisible by four, excluding several progressions.
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000

variable {m r s t N : ℕ}

theorem short_gap (hp : t.Prime) (hl : 3≤t) (h₁ : mult 3 (t-1)=8)
    (h₂ : mult 3 t=8) :
    (a (3*t-1)=8*a (t-1)+3 ∨ a (3*t-1)=8*a (t-1)+6) ∧
      ¬4∣a (3*t-1) ∧ Nat.gcd (a (t-1)) (a (3*t-1))∣6 := by
  have h₀ := OMA.A211384.prime_increment t hl hp
  have h₃ := increasing (show 3*(t-1)<3*t-1 by omega)
  have h₄ := increasing (show 3*t-1<3*t by omega)
  rw [mult_eq 3 (t-1),h₁] at h₃
  rw [mult_eq 3 t,h₂] at h₄
  obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega)
  have h₅ := (show 3∣a 2 by decide).trans (term_dvd (show 2∣3*t-1 by omega))
  have h₆ := (show 3∣a 2 by decide).trans (term_dvd (show 2∣t-1 by omega))
  have h₇ := Nat.dvd_sub (Nat.gcd_dvd_right (a (t-1)) (a (3*t-1)))
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) 8)
  refine ⟨by omega,by omega,?_⟩
  rcases (show a (3*t-1)-8*a (t-1)=3 ∨ a (3*t-1)-8*a (t-1)=6 by omega) with h|h
  · rw [h] at h₇;exact h₇.trans (by decide)
  rwa [h] at h₇

theorem avoid (hm : 13≤ m) (ha : a (2*m)=2*a (2*m-1)+1)
    (hw : mult 2 (2*m-1)=3) (ht : mult 2 m=7)
    (hn : 4*m-2<N) (he : ¬Earlier N)
    (hr : r.Prime) (hs : s.Prime) (hp : t.Prime)
    (hl : m<r) (hj : r<s) (hu : s<t) (hb : 3*t≤4*m-2) :
    (∀ d, d∣3*t-1 → ¬4∣a d) ∧
      (∀ d e, d∣t-1 → e∣3*t-1 → Nat.gcd (a d) (a e)∣6) ∧
      t%16≠11 ∧ t%28≠19 ∧ t%49≠33 ∧ t%52≠35 := by
  obtain ⟨_,_,h₁,h₂⟩ := stable_prime hm ha hw ht hn he hr hs hp hl hj hu hb
  obtain ⟨_,h₃,h₄⟩ := short_gap hp (by omega) h₁ h₂
  have h₅ (d : ℕ) (hd : d∣3*t-1) : ¬4∣a d := fun h => h₃ (h.trans (term_dvd hd))
  refine ⟨h₅,?_,?_,?_,?_,?_⟩
  · intro d e hd he
    exact (Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans (term_dvd hd))
      ((Nat.gcd_dvd_right ..).trans (term_dvd he))).trans h₄
  · exact fun h => h₅ 16 (by omega) (by decide +kernel)
  · exact fun h => h₅ 28 (by omega) (by decide +kernel)
  · exact fun h => h₅ 49 (by omega) (by decide +kernel)
  · exact fun h => h₅ 52 (by omega) (by decide +kernel)

theorem few_ap (hm : 13≤ m) (ha : a (2*m)=2*a (2*m-1)+1)
    (hw : mult 2 (2*m-1)=3) (ht : mult 2 m=7)
    (hn : 4*m-2<N) (he : ¬Earlier N) :
    ∀ r s t : ℕ, r.Prime → s.Prime → t.Prime → m<r → r<s → s<t →
      3*t≤4*m-2 → t%16≠11 := by
  intro r s t hr hs hp hl hj hu hb
  exact (avoid hm ha hw ht hn he hr hs hp hl hj hu hb).2.2.1

#print axioms short_gap
#print axioms avoid
#print axioms few_ap
end A211384Edge
