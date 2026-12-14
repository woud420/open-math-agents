import A211384GreedyOddMember

/-!
# A product with a unique allowable prime has prime-power cofactor
-/

namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

theorem forced_power {t p : ℕ} (ht : 0<t)
    (hf : ∀ q : ℕ, q.Prime → q∣t → q=p) : ∃ k : ℕ, t=p^k := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases he : t=1
    · exact ⟨0,he⟩
    obtain ⟨q,hq,r,hr⟩ := Nat.exists_prime_and_dvd he
    have hr' : 0<r := Nat.pos_of_mul_pos_left (by omega : 0<q*r)
    have := hq.two_le
    have hl : r<t := by nlinarith
    obtain ⟨k,hk⟩ := ih r hl hr' (fun x hx h => hf x hx (h.trans (by rw [hr];exact dvd_mul_left ..)))
    exact ⟨k+1,by rw [pow_succ',hr,hf q hq ⟨r,hr⟩,hk]⟩

theorem forced_tail {n s p : ℕ} {D : List ℕ} (ho : ¬2∣n) (hb : Smooth 53 n)
    (hd : s∣n) (ha : ∀ d∈D, ¬d∣n) (h : ∀ q∈primes53, q=p ∨ ∃ d∈D, (s*q)%d=0) :
    ∃ k : ℕ, n=s*p^k := by
  obtain ⟨t,ht⟩ := hd
  have ht' : 0<t := Nat.pos_of_mul_pos_left (by omega : 0<s*t)
  obtain ⟨k,hk⟩ := forced_power (p:=p) ht' (by
    intro q hq hv
    have hq' : q∣n := hv.trans (by rw [ht];exact dvd_mul_left ..)
    have hp := primes_ok53 ⟨q,Nat.lt_succ_of_le (hb q hq hq')⟩ hq
      (fun he => ho (he.trans hq'))
    refine (h q hp).resolve_right ?_
    rintro ⟨d,hw,he⟩
    exact ha d hw ((Nat.dvd_of_mod_eq_zero he).trans (by rw [ht];exact Nat.mul_dvd_mul_left _ hv)))
  exact ⟨k,by rwa [←hk]⟩

#print axioms forced_tail
end A211384GreedyTable.Fifth
