import A211384Track22RecoverFactor

/-!
# The only surviving shape for scaling factors at least four
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem Miss.single (h : Miss n p x 1 b) :
    26 ≤ x+1 ∧ x+1 < n ∧ ¬(x+1).Prime ∧ a (x+1) = a x+1 := by
  have he := h.shortfall
  have hh := increases x
  rw [accumulated,sum_range_one,Nat.add_zero,fee] at he
  split at he
  · rename_i hi
    exact ⟨hi.1,hi.2.1,hi.2.2,by omega⟩
  omega

theorem Miss.rough (h : Miss n p x w b) (ha : Prior n)
    (hn : p*x < n) (hl : Q p x ≤ b) (hp : 4 ≤ p) (hx : 6 ≤ x) :
    w = 1 ∧ 2 ∣ x ∧ 26 ≤ x+1 ∧ x+1 < n ∧ ¬(x+1).Prime ∧
      a (x+1)=a x+1 ∧ ∀ r : ℕ, r.Prime → r ∣ x+1 → p ≤ r := by
  have hh := h.below_four hp hn hl ha hx
  have he := h.cutoff
  have hw : w=1 := by by_contra! hc;exact hh (.inr (by omega))
  have ho : 2 ∣ x := by by_contra hc;exact hh (.inl hc)
  subst w
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.single
  refine ⟨rfl,ho,h₁,h₂,h₃,h₄,?_⟩
  rintro r hr ⟨d,hd⟩
  have hu : 1 < d := by
    by_contra! hg
    rcases Nat.eq_zero_or_pos d with hv|hv
    · rw [hv,Nat.mul_zero] at hd
      omega
    rw [show d=1 by omega,Nat.mul_one] at hd
    exact h₃ (hd.symm ▸ hr)
  have hv : r ≠ 2 := by intro hs;rw [hs] at hd;omega
  by_contra! ht
  exact h.no_first_factor ha hn hl (prime_iff.mpr hr) hv hu hd ht

theorem Miss.square_min (h : Miss n p x w b) (ha : Prior n)
    (hn : p*x < n) (hl : Q p x ≤ b) (hp : 4 ≤ p) (hx : 6 ≤ x) :
    p*p ≤ x+1 := by
  obtain ⟨_,_,_,_,hc,_,ht⟩ := h.rough ha hn hl hp hx
  obtain ⟨r,hr,d,hd⟩ := Nat.exists_prime_and_dvd (by omega : x+1 ≠ 1)
  have hi := ht r hr ⟨d,hd⟩
  have hf : d ≠ 1 := by intro hd';rw [hd',Nat.mul_one] at hd;exact hc (hd.symm ▸ hr)
  have hu := Nat.pos_of_mul_pos_left (show 0 < r*d by omega)
  obtain ⟨s,hs,hv⟩ := Nat.exists_prime_and_dvd hf
  have hh := ht s hs (hv.trans (by rw [hd];exact Nat.dvd_mul_left ..))
  rw [hd]
  exact Nat.mul_le_mul hi (hh.trans (Nat.le_of_dvd hu hv))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.Miss.single
#print axioms A211384Rounding.LastFall.Miss.rough
#print axioms A211384Rounding.LastFall.Miss.square_min
