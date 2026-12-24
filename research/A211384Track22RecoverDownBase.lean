import A211384Track22RecoverDownSum

/-!
# At most two powers of a fixed prime between the base and its triple
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

def PurePower (i : ℕ) := ∃ p k : ℕ, p.Prime ∧ i=p*p^k

theorem power_jumps_twice (hp : 2 ≤ p) (hi : i < j) (hj : j < k) :
    4*(p*p^i) ≤ p*p^k := by
  have he := Nat.pow_le_pow_left hp 2
  have hh := Nat.mul_le_mul_left p (Nat.pow_le_pow_right
    (by omega : 0 < p) (by omega : i+2 ≤ k))
  rw [Nat.pow_add,←Nat.mul_assoc] at hh
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_left _ he).trans hh

theorem power_count {S : Finset ℕ} (hp : 2 ≤ p)
    (ht : ∀ i ∈ S, x < i ∧ i ≤ 3*x ∧ ∃ k, i=p*p^k) :
    S.card ≤ 2 := by
  by_contra! hh
  have hs : S.Nonempty := card_pos.mp (by omega)
  let i := S.min' hs
  let k := S.max' hs
  have hi : i ∈ S := min'_mem S hs
  have hk : k ∈ S := max'_mem S hs
  have hx : ¬ S ⊆ {i,k} := by
    intro hl
    have ht := card_le_card hl
    have hv := card_insert_le i ({k} : Finset ℕ)
    rw [card_singleton] at hv
    omega
  obtain ⟨j,hj,hg⟩ := not_subset.mp hx
  simp only [mem_insert,mem_singleton,not_or] at hg
  have hi' : i < j := lt_of_le_of_ne (min'_le S j hj) (Ne.symm hg.1)
  have hk' : j < k := lt_of_le_of_ne (le_max' S j hj) hg.2
  obtain ⟨h₁,_,u,hu⟩ := ht i hi
  obtain ⟨_,_,v,hv⟩ := ht j hj
  obtain ⟨_,h₂,w,hw⟩ := ht k hk
  have h₃ : u < v := by
    by_contra! h
    have := Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by omega : 0 < p) h)
    omega
  have h₄ : v < w := by
    by_contra! h
    have := Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by omega : 0 < p) h)
    omega
  have := power_jumps_twice hp h₃ h₄
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.power_jumps_twice
#print axioms A211384Rounding.LastFall.power_count
