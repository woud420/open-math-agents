import A211384Track22RecoverScaleThird

/-!
# Counting distinct primes at each forced reset
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem extra_prime (hi : 2 ≤ i) (he : a i=modulus i)
    (hp : p.Prime) (hd : p ∣ i) :
    ∃ q : ℕ, q.Prime ∧ q ∣ i ∧ q ≠ p := by
  obtain ⟨b,hb⟩ := hd
  have h₀ := Nat.pos_of_mul_pos_left (show 0 < p*b by omega)
  have hl := lt_index hp.one_lt h₀
  have hv : ¬cover p p b := by
    intro hc
    have hh := pitch hp.one_lt h₀
    rw [modulus_repeated (prime_iff.mpr hp) h₀ hc,Nat.one_mul,←hb,←he] at hh
    have := PowerLoss.strict_index (show b < i by omega)
    omega
  unfold cover at hv
  push Not at hv
  obtain ⟨d,hd',hh,hp',_⟩ := hv
  obtain ⟨q,hq,hh'⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
  exact ⟨q,hq,(hh'.trans hh).trans ⟨p,by rw [hb,Nat.mul_comm]⟩,fun hg => hp' (hg ▸ hh')⟩

theorem FirstTie.three_primes (h : FirstTie n z x y) (hi : 300 ≤ i) (hl : i < n)
    (hg : 2*a (i-1) < a i) : 3 ≤ i.primeFactors.card := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : i ≠ 1)
  obtain ⟨q,hq,he,hn⟩ := extra_prime (by omega) (reset_large (by omega) hg) hp hd
  have hu := ((Nat.coprime_primes hp hq).mpr (Ne.symm hn)).mul_dvd_of_dvd_of_dvd hd he
  obtain ⟨r,hr,hr',hp',hq'⟩ := h.normal_pair hi hl hg hp hq hu (Ne.symm hn)
  have ht : ({r,q,p} : Finset ℕ) ⊆ i.primeFactors := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact Nat.mem_primeFactors.mpr ⟨hr,hr',by omega⟩
    · exact Nat.mem_primeFactors.mpr ⟨hq,he,by omega⟩
    exact Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩
  have := Finset.card_le_card ht
  simpa [hn,hp',hq'] using this

theorem BestTie.twin_base_count (h : BestTie n z x (x+2)) (hp : x.Prime)
    (hq : (x+2).Prime) (hz : 299 ≤ z) : 3 ≤ (z+1).primeFactors.card := by
  have := h.floor
  exact h.three_primes (by omega) (by omega)
    (by rw [Nat.add_sub_cancel];exact (h.twin_surge hp hq).1)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.extra_prime
#print axioms A211384Rounding.LastFall.FirstTie.three_primes
#print axioms A211384Rounding.LastFall.BestTie.twin_base_count
