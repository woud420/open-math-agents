import A211384Track22RecoverInnerClose

/-!
# Every jump on at most three primes is too small
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem EarlierSquares.inner_bound (hs : EarlierSquares w) (h : Prior n)
    (hn : y < n) (hw : (2^128)^4 ≤ w) (hy : w ≤ 21*y) (hu : y < w)
    (hc : TieLeast p (p*x)) (ht : y < p*x) (hl : 4*(p*x) ≤ 6*y+6)
    (hk : (x.primeFactors.erase p).card ≤ 2) :
    8*w^4*modulus (p*x) ≤ a y^2 := by
  have hx := Nat.pos_of_mul_pos_left (show 0 < p*x by omega)
  by_cases ha : Apart p x
  · exact inner_apart h hc hx (by omega) hn hw hy ha
  unfold Apart at ha
  push Not at ha
  obtain ⟨r,s,hr,hs',hh,hg,ha⟩ := ha
  obtain ⟨d,hd,rfl,he⟩ := only_two hx hr hs' hh hg hk
  exact hs.inner_triple h hn hw hy hu hc.1 hs'.1 hr.1 hh hg ha hd he ht hl

theorem EarlierSquares.inner_card (hs : EarlierSquares w) (h : Prior n)
    (hn : y < n) (hw : (2^128)^4 ≤ w) (hy : w ≤ 21*y) (hu : y < w)
    (hc : TieLeast p (p*x)) (ht : y < p*x) (hl : 4*(p*x) ≤ 6*y+6)
    (hm : a y^2 < 8*w^4*(a (p*x)-a (p*x-1))) :
    3 ≤ (x.primeFactors.erase p).card := by
  by_contra! hk
  have he := step_le (show 3 ≤ p*x by omega)
  exact hm.not_ge ((Nat.mul_le_mul_left _ (by omega :
    a (p*x)-a (p*x-1) ≤ modulus (p*x))).trans
      (hs.inner_bound h hn hw hy hu hc ht hl (by omega)))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.EarlierSquares.inner_bound
#print axioms A211384Rounding.LastFall.EarlierSquares.inner_card
