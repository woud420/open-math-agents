import A211384Track22RecoverInnerBound

/-!
# A large jump on at least four distinct primes
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem EarlierSquares.four (hs : EarlierSquares w) (h : Prior n) (hn : w < n)
    (hw : 2^17 ≤ w.log2) (hi : a w*a w < a (2*w)) :
    ∃ y p x, w ≤ 21*y ∧ y ≤ w ∧ y < p*x ∧ p*x ≤ 2*y ∧
      TieLeast p (p*x) ∧ 3 ≤ (x.primeFactors.erase p).card ∧
      a y^2 < 8*w^4*(a (p*x)-a (p*x-1)) ∧
      (y=w ∧ a (2*w) < 2*w*(a (p*x)-a (p*x-1)) ∨ 4*(p*x) ≤ 6*y+6) := by
  have hb := log_floor hw
  rcases hs.alternative h hn hw hi with ⟨p,x,hu,hl,hp,hk,hd⟩|⟨t,ht,hu,hl,he,hm⟩
  · refine ⟨w,p,x,by omega,le_rfl,hu,hl,hp,hk,?_,.inl ⟨rfl,hd⟩⟩
    rw [Nat.pow_two]
    have hh := Nat.pow_le_pow_right (show 0 < w by omega) (show 1 ≤ 4 by decide)
    rw [Nat.pow_one] at hh
    exact (hi.trans hd).trans_le (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨p,x,hx,hy,hp,hd⟩ := hs.shift h hn hb ht hu hl he hm
  have hk := hs.inner_card h (by omega : 5*t < n) hb (by omega) (by omega)
    hp hx (by omega) hd
  exact ⟨5*t,p,x,by omega,by omega,hx,by omega,hp,hk,hd,.inr (by omega)⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.EarlierSquares.four
