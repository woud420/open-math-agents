import A211384Track22RecoverInnerWeight

/-!
# Bounding every triple in the shorter interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem EarlierSquares.inner_triple (hs : EarlierSquares w) (h : Prior n)
    (hn : y < n) (hw : (2^128)^4 ≤ w) (hy : w ≤ 21*y) (hu : y < w)
    (hp : IsPrime p) (hs' : IsPrime s) (hr : IsPrime r)
    (hh : p < s) (hg : s < r) (hc : r < p*s)
    (hd : 0 < d) (he : (s*(r*d)).primeFactors.erase p = {r,s})
    (ht : y < p*(s*(r*d))) (hl : 4*(p*(s*(r*d))) ≤ 6*y+6) :
    8*w^4*modulus (p*(s*(r*d))) ≤ a y^2 := by
  have h₁ := hp.large
  have h₂ : p*(s*(r*d)) ≤ 2*y := by omega
  by_cases ho : 2 < p
  · exact inner_product h hn hw hy hd hp hh hc ht h₂
      (inner_odd h hn hp hs' hr ho hh hg hd he hl)
  have ha : p = 2 := by omega
  subst p
  by_cases hb : 5 ≤ s
  · exact inner_product h hn hw hy hd hp hh hc ht h₂ (inner_even_long h hn hb hg hd he hl)
  have hm := odd_prime_not_even hs' (by omega)
  have h₃ : s = 3 := by omega
  subst s
  have hk := odd_prime_not_even hr (by omega)
  have h₄ : r = 5 := by omega
  subst r
  rw [←Nat.mul_assoc 3 5] at he
  rw [show 2*(3*(5*d))=30*d by omega]
  exact hs.inner_thirty h hn hw hy hu hd (by omega) (by omega) he

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.EarlierSquares.inner_triple
