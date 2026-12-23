import A211384Track22RecoverDual

/-!
# The exact two residues governing a three-step pattern after a multiple of twelve
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem upper_multiple (hi : 3 ≤ i) (hd : modulus i ∣ y) (hy : a (i-1) < y) :
    a i ≤ y := by
  obtain ⟨u,rfl⟩ := hd
  rw [recurrence hi,Nat.mul_comm (modulus i) u]
  rw [Nat.mul_comm (modulus i) u] at hy
  exact Nat.mul_le_mul_right _ ((Nat.div_lt_iff_lt_mul (modulus_pos i)).mpr hy)

theorem residue_pair (hx : 5 ≤ x) (hi : x.Prime) (hh : 2 ∣ x-1) :
    a (x+1) = a (x-1)+3 ∧ a (x+2) = a (x+1)+1 ↔
    modulus (x+1) ∣ a (x-1)+3 ∧ modulus (x+2) ∣ a (x-1)+4 := by
  have he := prime_step (prime_iff.mpr hi) (by omega)
  constructor
  · rintro ⟨h₁,h₂⟩
    have hs := modulus_dvd (show 3 ≤ x+1 by omega)
    have ht := modulus_dvd (show 3 ≤ x+2 by omega)
    rw [h₁] at hs
    rw [h₂,h₁,show a (x-1)+3+1=a (x-1)+4 by omega] at ht
    exact ⟨hs,ht⟩
  rintro ⟨h₁,h₂⟩
  have hg := clock_dvd hh clock_2
  have hf := clock_dvd (by omega : 2 ∣ x+1) clock_2
  have hs := upper_multiple (by omega) h₁ (by rw [Nat.add_sub_cancel];omega)
  have ht := upper_multiple (by omega) h₂ (by rw [show x+2-1=x+1 by omega];omega)
  have hj := increases x
  have hk := increases (x+1)
  rw [show x+1+1=x+2 by omega] at hk
  omega

theorem miss_two (hx : 26 ≤ x) (hi : x.Prime) (hh : 3 ∣ x+2)
    (hn : x+2 < n) (hs : b*accumulated modulus x 2 < a x) :
    Miss n p x 2 b ↔ Q p (x+2) = b+1 ∧
      modulus (x+1) ∣ a (x-1)+3 ∧ modulus (x+2) ∣ a (x-1)+4 := by
  have ho := prime_exclude hi (by decide : 1 < 2) (by omega)
  rw [miss_iff (by omega) hs,←residue_pair (by omega) hi (by omega)]
  have he := prime_step (prime_iff.mpr hi) (by omega)
  have hg := clock_dvd (by omega : 2 ∣ x-1) clock_2
  have hf := clock_dvd (by omega : 2 ∣ x+1) clock_2
  have hj := increases x
  have hk := increases (x+1)
  rw [show x+1+1=x+2 by omega] at hk
  have hp : ¬(x+1).Prime := fun h => prime_exclude h (by decide : 1 < 2) (by omega) (by omega)
  have hq : ¬(x+2).Prime := fun h => prime_exclude h (by decide : 1 < 3) (by omega) hh
  have ht : accumulated (fee n) x 2=4 := by
    have h₁ : fee n (x+1)=2 := if_pos ⟨by omega,by omega,hp⟩
    have h₂ : fee n (x+2)=2 := if_pos ⟨by omega,hn,hq⟩
    rw [accumulated,Finset.sum_range_succ,Finset.sum_range_one,Nat.add_zero,
      show x+1+1=x+2 by omega,h₁,h₂]
  rw [ht]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.upper_multiple
#print axioms A211384Rounding.LastFall.residue_pair
#print axioms A211384Rounding.LastFall.miss_two
