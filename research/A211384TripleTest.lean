import A211384ShortAnyJump

/-!
# A necessary and sufficient test for a doubling quotient of two
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace Triple
open A211384Drop

variable {n p q r b k m j R V : ℕ}

theorem greedy_min (hn : 3 ≤ n) (hb : a (n-1) < b) (hm : M n ∣ b) :
    a n ≤ b := by
  obtain ⟨c,rfl⟩ := hm
  rw [mul_comm (M n)] at hb ⊢
  have h := (Nat.div_lt_iff_lt_mul (modulus_pos hn)).mpr hb
  change a (n-1)/M n+1 ≤ c at h
  rw [recurrence n hn]
  exact Nat.mul_le_mul_right _ h

/-- The first test below uses the final window. The second uses only
doubled proper divisors, so its inputs are at most n. -/
theorem double_iff (hn : 3 ≤ n) :
    mult 2 n = 2 ↔ a (2*n-1)<2*a n ∧
      ∀ p ∈ n.primeFactors, a (2*(n/p)) ∣ 2*a n := by
  have hpos : 0 < n := by omega
  constructor
  · intro hv
    have h : a (2*n) = 2*a n := by rw [mult_eq,hv]
    rw [←h]
    exact ⟨increasing (by omega),fun p hp =>
      term_dvd (Nat.mul_dvd_mul_left 2
        (Nat.div_dvd_of_dvd (Nat.mem_primeFactors.mp hp).2.1))⟩
  rintro ⟨hl,hc⟩
  have hm : M (2*n) ∣ 2*a n := by
    apply from_cofactors (by omega)
    intro p hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    rcases hp.dvd_mul.mp hd with hd|hd
    · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd,
        Nat.mul_div_cancel_left n (by decide : 0 < 2)]
      exact dvd_mul_left ..
    rw [Nat.mul_div_assoc 2 hd]
    exact hc p (Nat.mem_primeFactors.mpr ⟨hp,hd,hpos.ne'⟩)
  have h := greedy_min (by omega) hl hm
  rw [mult_eq 2 n] at h
  exact le_antisymm (Nat.le_of_mul_le_mul_right h (pos _ hpos)) (mult_lower hpos _)

theorem factors (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    (p*(q*r)).primeFactors = {p,q,r} := by
  rw [Nat.primeFactors_mul hp.ne_zero (Nat.mul_pos hq.pos hr.pos).ne',
    Nat.primeFactors_mul hq.ne_zero hr.ne_zero,hp.primeFactors,hq.primeFactors,
    hr.primeFactors]
  ext t
  simp only [Finset.mem_union,Finset.mem_singleton,Finset.mem_insert]

theorem triple_iff (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    mult 2 (p*(q*r))=2 ↔ a (2*(p*(q*r))-1)<2*a (p*(q*r)) ∧
      a (2*(q*r)) ∣ 2*a (p*(q*r)) ∧ a (2*(p*r)) ∣ 2*a (p*(q*r)) ∧
      a (2*(p*q)) ∣ 2*a (p*(q*r)) := by
  have hn : 3≤p*(q*r) := (show 3≤2*(2*2) by decide).trans
    (Nat.mul_le_mul hp.two_le (Nat.mul_le_mul hq.two_le hr.two_le))
  have hq' : p*(q*r)/q = p*r := by rw [mul_left_comm, Nat.mul_div_cancel_left _ hq.pos]
  have hr' : p*(q*r)/r = p*q := by rw [←mul_assoc,Nat.mul_div_cancel _ hr.pos]
  rw [double_iff hn, factors hp hq hr]
  simp only [Finset.forall_mem_insert, Finset.mem_singleton,forall_eq,  hq',hr',
    Nat.mul_div_cancel_left _ hp.pos]

end Triple

end A211384Short
#print axioms A211384Short.Triple.double_iff
#print axioms A211384Short.Triple.triple_iff
