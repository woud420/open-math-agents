import A211384Track22RecoverWeight

/-!
# Counting indices with two distinct odd factors
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

def Twin (x s r : ℕ) : Prop :=
  2 < s ∧ s < r ∧ x.primeFactors.erase 2 = {r,s}

theorem Twin.contains (h : Twin x s r) :
    r ∈ x.primeFactors ∧ s ∈ x.primeFactors ∧ 5 ≤ r := by
  obtain ⟨hl,ht,he⟩ := h
  have hr := (Finset.mem_erase.mp (show r ∈ x.primeFactors.erase 2 by rw [he];simp)).2
  have hp := (Nat.mem_primeFactors.mp hr).1
  exact ⟨hr,(Finset.mem_erase.mp (show s ∈ x.primeFactors.erase 2 by rw [he];simp)).2,by
    by_contra! hb
    rw [show r=4 by omega] at hp
    exact (by decide : ¬Nat.Prime 4) hp⟩

theorem Twin.basis (h : Twin x s r) {p : ℕ} (ht : p ≠ 2) (hl : p ≠ s)
    (hu : p ≠ r) : x.factorization p = 0 := by
  have hy := (Nat.mem_primeFactors.mp h.contains.1).2.2
  by_cases hh : p.Prime
  · apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have he := mem_erase.mpr ⟨ht,Nat.mem_primeFactors.mpr ⟨hh,hd,hy⟩⟩
    rw [h.2.2,mem_insert,mem_singleton] at he
    exact he.elim hu hl
  exact Nat.factorization_eq_zero_of_not_prime _ hh

theorem Twin.equal (h : Twin x s r) (g : Twin y s r) (h₁ : x.factorization 2 = y.factorization 2)
    (h₂ : x.factorization s = y.factorization s) (h₃ : x.factorization r = y.factorization r) :
    x = y := by
  apply Nat.eq_of_factorization_eq (Nat.mem_primeFactors.mp h.contains.1).2.2
    (Nat.mem_primeFactors.mp g.contains.1).2.2
  intro p
  by_cases hd : p=2
  · rwa [hd]
  by_cases hs : p=s
  · rwa [hs]
  by_cases hr : p=r
  · rwa [hr]
  rw [h.basis hd hs hr,g.basis hd hs hr]

theorem twin_digits {S : Finset ℕ} (hw : w.log2 < 2^k)
    (hl : ∀ x ∈ S, x ≤ w ∧ Twin x s r) : S.card ≤ (2^k)^3 := by
  let L := range (2^k)
  let f := fun x : ℕ => (x.factorization 2,x.factorization s,x.factorization r)
  have hc : S.card ≤ (L ×ˢ L ×ˢ L).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      obtain ⟨hh,ht⟩ := hl x hx
      have he (p : ℕ) (hp : 2 ≤ p) : x.factorization p ∈ L := by
        have hs : x ≠ 0 := (Nat.mem_primeFactors.mp ht.contains.1).2.2
        have hg : p^x.factorization p ≤ x := Nat.ordProj_le p hs
        apply mem_range.mpr
        by_contra! hu
        have h₁ := (Nat.pow_le_pow_right (by decide : 0 < 2)
          (show w.log2+1 ≤ x.factorization p by omega)).trans
          ((Nat.pow_le_pow_left hp _).trans hg)
        exact (Nat.lt_log2_self (n:=w)).not_ge (h₁.trans hh)
      have hs := ht.1
      have hr := ht.2.1
      exact mem_product.mpr ⟨he 2 (by decide),mem_product.mpr ⟨he s (by omega),he r (by omega)⟩⟩
    intro x hx y hy he
    simp only [f,Prod.mk.injEq] at he
    exact (hl x hx).2.equal (hl y hy).2 he.1 he.2.1 he.2.2
  simpa only [L,card_product,card_range,Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc] using hc

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.Twin.contains
#print axioms A211384Rounding.LastFall.Twin.basis
#print axioms A211384Rounding.LastFall.Twin.equal
#print axioms A211384Rounding.LastFall.twin_digits
