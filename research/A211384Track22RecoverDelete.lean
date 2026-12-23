import A211384Track22RecoverCover

/-!
# Coverage by deletions of the primes above the least prime
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

/-- The intervals [x/r,px/r] for the other prime divisors do not overlap internally. -/
def Apart (p x : ℕ) :=
  ∀ r s, Factor x r → Factor x s → p < s → s < r → p*s ≤ r

theorem gap_divisors (h : Prior n) (hc : TieLeast p (p*x)) (hx : 0 < x)
    (hw : x ≤ w) (hn : w < n) (ha : Apart p x) :
    (w+1470)^16*orbitShares p x ≤ (4413*(3*p)^(x.primeFactors.erase p).card)^16*a w := by
  let l := x.primeFactors.erase p
  let f := fun s => x/s
  have hl (s) (hs : s∈l) : Factor x s ∧ p<s ∧ 0<f s ∧ s*f s=x := by
    obtain ⟨he,ht⟩ := Finset.mem_erase.mp hs
    obtain ⟨hp,hv,_⟩ := Nat.mem_primeFactors.mp ht
    have hg := hc.2 s ⟨prime_iff.mpr hp,hv.trans (Nat.dvd_mul_left ..)⟩
    exact ⟨⟨prime_iff.mpr hp,hv⟩,by omega,(tie_mass_div ht).1,Nat.mul_div_cancel' hv⟩
  have hf : Set.InjOn f l := by
    intro r hr s hs he
    apply Nat.mul_right_cancel (hl s hs).2.2.1
    rw [←he,(hl r hr).2.2.2,he,(hl s hs).2.2.2]
  have hu : ∀ i∈l.image f, 1 ≤ i ∧ p*i ≤ w := by
    intro i hi
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨_,ht,hv,he⟩ := hl s hs
    exact ⟨hv,(Nat.mul_le_mul_right _ ht.le).trans (he.le.trans hw)⟩
  have ho : ∀ i∈l.image f, ∀ j∈l.image f, i < j → p*i ≤ j := by
    intro i hi j hj hij
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hp,_,hv,h₁⟩ := hl r hr
    obtain ⟨hq,ht,_,h₂⟩ := hl s hs
    have h₃ := Nat.mul_lt_mul_of_pos_left hij (by omega : 0<s)
    have h₄ : s<r := Nat.lt_of_mul_lt_mul_right (by omega : s*f r<r*f r)
    have h₅ := ha r s hp hq ht h₄
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<s)
    rw [←Nat.mul_assoc,Nat.mul_comm s,h₂,←h₁]
    exact Nat.mul_le_mul_right _ h₅
  have ht := gap_chain h hc.1.large (by decide) hu ho (by omega) hn
  rw [prod_image hf,card_image_of_injOn hf,show a 1=1 by decide,Nat.mul_one] at ht
  exact ht

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.gap_divisors
