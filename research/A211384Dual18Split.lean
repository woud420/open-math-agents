import A211384Dual18Aggregate

/-!
# At most two deletions below the wide floor

For d>2500000, three distinct deleted primes larger than d/12000
would have product greater than d. Rows below eight can be retained
in the gain calculation, since their doubled terms are at most 39.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}

variable {K : ℕ}

def wideRows (d : ℕ) := d.primeFactors.filter (fun p => 12000≤d/p)

theorem short_count (hd : 2500000<d) :
    d.primeFactors.card ≤ (wideRows d).card+2 := by
  have h₀ : wideRows d ⊆ d.primeFactors := Finset.filter_subset ..
  have h₁ := Finset.card_sdiff_add_card_eq_card h₀
  by_contra hno
  obtain ⟨p,hp,q,hq,r,hr,hpq,hpr,hqr⟩ := Finset.two_lt_card.mp
    (show 2<(d.primeFactors \ wideRows d).card by omega)
  have h (x : ℕ) (hx : x∈d.primeFactors \ wideRows d) : d<x*12000 := by
    obtain ⟨hx,hl⟩ := Finset.mem_sdiff.mp hx
    have h₂ : d/x<12000 :=
      lt_of_not_ge fun hh => hl (Finset.mem_filter.mpr ⟨hx,hh⟩)
    simpa only [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hx)] using
      Nat.mul_lt_mul_of_pos_left h₂ (Nat.prime_of_mem_primeFactors hx).pos
  have ht : ({p,q,r} : Finset ℕ) ⊆ d.primeFactors := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with hi|hi|hi
    · exact hi.symm ▸ (Finset.mem_sdiff.mp hp).1
    · exact hi.symm ▸ (Finset.mem_sdiff.mp hq).1
    exact hi.symm ▸ (Finset.mem_sdiff.mp hr).1
  have h₂ : p*q*r∣d := by
    have hg := (Finset.prod_dvd_prod_of_subset _ _ (fun x => x) ht).trans (Nat.prod_primeFactors_dvd d)
    simpa [hpq,hpr,hqr,mul_assoc] using hg
  have h₃ := Nat.le_of_dvd (show 0<d by omega) h₂
  have h₄ := Nat.mul_lt_mul_of_lt_of_le (h p hp) (h q hq).le (lt_trans (by omega) (h q hq))
  have h₅ : d*d*d<12000^3*d := by
    calc
      _ < (p*12000*(q*12000))*(r*12000) :=
        Nat.mul_lt_mul_of_lt_of_le h₄ (h r hr).le (lt_trans (by omega) (h r hr))
      _ = 12000^3*(p*q*r) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h₃
  have h₆ := Nat.lt_of_mul_lt_mul_right h₅
  have := Nat.mul_le_mul hd.le hd.le
  omega

theorem small_row_gain (hp : p∈d.primeFactors) (_hq : q∈d.primeFactors) (hl : d/p<8) :
    gain (d/p) (d/q)≤39 := by
  have h₀ : gain (d/p) (d/q) ∣ a (2*(d/p)) :=
    (Nat.div_dvd_of_dvd (show (a (d/p)).gcd (a (d/q))∣
      (a (2*(d/p))).gcd (a (2*(d/q))) from ⟨_,(gain_eq ..).symm⟩)).trans (Nat.gcd_dvd_left ..)
  exact ((Nat.le_of_dvd (pos _ (Nat.mul_pos (by decide) (row_pos hp))) h₀).trans
    (increasing.monotone (by omega : 2*(d/p)≤14))).trans_eq (by decide)

theorem all_small (hk : 39≤K) (hg : ¬Grows d (K+1)) :
    Small d (K+1) d.primeFactors := by
  intro p hp q hq hpq
  by_cases h₀ : 8≤d/p
  · by_cases h₁ : 8≤d/q
    · exact small_iff.mp hg p (Finset.mem_filter.mpr ⟨hp,h₀⟩)
        q (Finset.mem_filter.mpr ⟨hq,h₁⟩) hpq
    rw [gain_symm]
    exact Nat.lt_succ_of_le ((small_row_gain hq hp (by omega)).trans hk)
  exact Nat.lt_succ_of_le ((small_row_gain hp hq (by omega)).trans hk)

end A211384Dual18
#print axioms A211384Dual18.short_count
#print axioms A211384Dual18.all_small
