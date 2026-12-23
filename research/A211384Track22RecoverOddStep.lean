import A211384Track22RecoverOddSize

/-!
# Excluding close triples with an admissible product comparison
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FitPair.paid (hf : FitPair p s r) (h : Prior n) (hp : IsPrime p) (hs : IsPrime s)
    (ho : 2 < s) (hg : s < r) (hc : r < p*s) (hm : p < s) (ht : 0 < t)
    (he : (s*(r*t)).primeFactors.erase p = {r,s})
    (hw : 2^68 ≤ w) (hu : w < p*(s*(r*t))) (hl : p*(s*(r*t)) ≤ 2*w) (hn : w < n) :
    2*w*modulus (p*(s*(r*t))) ≤ a w*a w := by
  have h₁ := hf.modulus_bound h hp hs ho hg ht he hl hn
  have h₂ := close_size hm.le ht hc
  have hv : s*t ≤ w := by
    have hh := Nat.mul_le_mul_right (s*(r*t)) (show 2 ≤ p from hp.large)
    have ht' := Nat.mul_le_mul_left s (Nat.le_mul_of_pos_left t (by omega : 0 < r))
    omega
  have hd := close_term h hn hw hv (hu.le.trans h₂)
  rw [Nat.mul_comm (2*w)]
  exact (Nat.mul_le_mul_left _ hd).trans h₁

theorem only_two (hx : 0 < x) (hr : Factor x r) (hs : Factor x s)
    (hh : p < s) (hu : s < r) (hc : (x.primeFactors.erase p).card ≤ 2) :
    ∃ t, 0 < t ∧ x=s*(r*t) ∧ x.primeFactors.erase p = {r,s} := by
  have hd := (hr.1.coprime_of_not_dvd (fun h => by
    have := Nat.le_of_dvd (by omega : 0 < s) h
    omega)).symm.mul_dvd_of_dvd_of_dvd hs.2 hr.2
  obtain ⟨t,ht⟩ := hd
  have hv : ({r,s} : Finset ℕ) ⊆ x.primeFactors.erase p := by
    intro i hi
    rw [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact Finset.mem_erase.mpr ⟨by omega,Nat.mem_primeFactors.mpr
        ⟨prime_iff.mp hr.1,hr.2,hx.ne'⟩⟩
    exact Finset.mem_erase.mpr ⟨by omega,Nat.mem_primeFactors.mpr
      ⟨prime_iff.mp hs.1,hs.2,hx.ne'⟩⟩
  refine ⟨t,Nat.pos_of_mul_pos_left (ht ▸ hx : 0 < s*r*t),by rw [ht,Nat.mul_assoc],?_⟩
  exact (Finset.eq_of_subset_of_card_le hv
    (by rw [Finset.card_pair (by omega : r≠s)];exact hc)).symm

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FitPair.paid
#print axioms A211384Rounding.LastFall.only_two
