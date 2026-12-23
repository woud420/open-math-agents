import A211384Track22ActualShiftPrime

/-!
# The smaller prime at a semiprime crossing is at most twice the row prime
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem shift_last_prime_limit (p : ℕ) (hp : 2 ≤ p) :
    ∃ w, ∀ q z c, Peak p q z → 2*(2*p+1)*(2*p+1) ≤ q → w ≤ z →
      Q p (q*z) < c → c ≤ Q p z →
      ∃ i, z < i ∧ Exit p (q*z) c i ∧ (q-2)*z < i ∧
        a (16*(2*p+1))*a (i/(2*p+1)) < a i-a (i-1) ∧
        ∀ r s : ℕ, r.Prime → s.Prime → r ≤ s → r*s=i → r ≤ 2*p := by
  obtain ⟨w,hw⟩ := shift_dilated p (a (16*(2*p+1))) hp
  obtain ⟨t,ht⟩ := large_semiprime (2*p+1) (by omega)
  refine ⟨w+t,?_⟩
  intro q z c h hq hz hd hc
  obtain ⟨i,hi,g,hl,hj,hm⟩ := hw q z c h hq (by omega) hd hc
  have hh := g.upto
  have hs := lt_index hp (show 0 < q*z by omega)
  rw [←Nat.mul_assoc] at hs
  refine ⟨i,hi,g,hl,hj,?_⟩
  intro r s hr hs' ho he
  exact Nat.le_of_lt_succ (ht _ i h.before (by omega) (by omega) hm r s hr hs' ho he)

theorem shift_last_binary :
    ∃ w, ∀ q z c, Peak 2 q z → 50 ≤ q → w ≤ z →
      Q 2 (q*z) < c → c ≤ Q 2 z →
      ∃ i, z < i ∧ Exit 2 (q*z) c i ∧ (q-2)*z < i ∧
        a 80*a (i/5) < a i-a (i-1) ∧
        ∀ r s : ℕ, r.Prime → s.Prime → r ≤ s → r*s=i → r=2 ∨ r=3 := by
  obtain ⟨w,hw⟩ := shift_last_prime_limit 2 (by decide)
  refine ⟨w,?_⟩
  intro q z c h hq hz hd hc
  obtain ⟨i,hi,g,hl,hj,hm⟩ := hw q z c h hq hz hd hc
  refine ⟨i,hi,g,hl,hj,?_⟩
  intro r s hr hs ho he
  have := hm r s hr hs ho he
  have := hr.two_le
  have : r ≠ 4 := fun he => (by decide : ¬Nat.Prime 4) (he ▸ hr)
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.shift_last_prime_limit
#print axioms A211384Rounding.LastFall.shift_last_binary
