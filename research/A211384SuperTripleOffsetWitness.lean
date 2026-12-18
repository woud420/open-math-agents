import A211384SuperTripleOffsetAnyDrop

/-!
# Prime deletions that retain a large factor after cancellation
-/
namespace SuperGrowth.Triple.Offset
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 4000000
variable {p q x y d m n k u v C A D t : ℕ}

open PairWindow
/-- Every common multiple at the prime deletions is a multiple of M. -/
theorem modulus_cover (h : ∀ q : ℕ, q.Prime → q∣n → a (n/q)∣A) : M n∣A := by
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨⟨m,hm⟩,hl⟩ := Nat.mem_properDivisors.mp hd
  obtain ⟨q,hq,t,ht⟩ := Nat.exists_prime_and_dvd (show m≠1 by rintro rfl;omega)
  have hs : n=q*(d*t) := by rw [hm,ht];ring
  exact (term_dvd (show d∣n/q by rw [hs,Nat.mul_div_cancel_left _ hq.pos];exact dvd_mul_right ..)).trans (h q hq ⟨_,hs⟩)

theorem row_split (hn : 0<n) (hp : 2≤p) (hd : p∣n) :
    row n p*a (n/p)=M n := Nat.div_mul_cancel
      (Finset.dvd_lcm (f:=a) (Nat.mem_properDivisors.mpr
        ⟨Nat.div_dvd_of_dvd hd,Nat.div_lt_self hn hp⟩))

def missing (n p q : ℕ) := a (n/q)/(a (n/q)).gcd (a (n/p))

theorem missing_iff (hn : 0<n) (hq : q.Prime) (hd : q∣n) :
    missing n p q∣A ↔ a (n/q)∣A*a (n/p) := by
  have hx := apos (Nat.div_pos (Nat.le_of_dvd hn hd) hq.pos)
  have hg := Nat.gcd_pos_of_pos_left (a (n/p)) hx
  constructor
  · intro h
    refine dvd_trans ?_ (Nat.mul_dvd_mul h (Nat.gcd_dvd_right (a (n/q)) (a (n/p))))
    rw [missing,Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
  intro h
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_right hg
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left ..),mul_assoc,
    Nat.div_mul_cancel (Nat.gcd_dvd_right ..)]
  exact h

theorem supplies (hn : 0<n) (hp : 2≤p) (hd : p∣n) (ha : ¬row n p∣A) :
    ∃ q : ℕ, q.Prime ∧ q∣n ∧ p≠q ∧ missing n p q∣row n p ∧ ¬missing n p q∣A := by
  by_contra! h
  apply ha
  apply Nat.dvd_of_mul_dvd_mul_right (apos (Nat.div_pos (Nat.le_of_dvd hn hd) (by omega)))
  rw [row_split hn hp hd]
  apply modulus_cover
  intro q hq hq'
  by_cases he : p=q
  · rw [he];exact dvd_mul_left ..
  apply (missing_iff hn hq hq').mp
  apply h q hq hq' he
  rw [missing_iff hn hq hq',row_split hn hp hd,←row_split hn hq.two_le hq']
  exact dvd_mul_left ..

end SuperGrowth.Triple.Offset
#print axioms SuperGrowth.Triple.Offset.missing_iff
#print axioms SuperGrowth.Triple.Offset.supplies
