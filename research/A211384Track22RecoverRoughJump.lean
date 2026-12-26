import A211384Track22RecoverRoughBits

/-!
# Large semiprime contributions require a small prime factor
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

variable {h L : ℕ}

theorem FirstTie.rough_limit (ht : FirstTie n z x y) (hw : RoughWindow z k L h)
    (hi : z ≤ i) (hn : i < n) (hr : r.Prime) (hs : s.Prime)
    (he : i = r*s) (hl : r ≤ s) (ha : 3*2^(14*h) ≤ r) :
    18*z*modulus i ≤ a i := by
  have hm := hw.toStepWindow.depth
  have hh := ht.rough_price hw.toStepWindow hn he ha (ha.trans hl)
    (by omega) (hw.fits.trans hi) hw.term
  have hv := semi_mod (prime_iff.mpr hr) (prime_iff.mpr hs)
  rw [←he] at hv
  exact (Nat.mul_le_mul_left _ hv).trans hh

theorem FirstTie.rough_bit (ht : FirstTie n z x y) (hw : RoughWindow z k L h)
    (hi : RestJump z t i) (hl : 2*t ≤ 3*z)
    (hr : r.Prime) (hs : s.Prime) (he : i = r*s) (hg : r ≤ s) :
    r < 3*2^(14*h) := by
  have hn := ht.floor
  have hx := hi.left
  have hy := hi.right
  have hz := ht.after_two
  have hj := step_le (show 3 ≤ i by omega)
  have hh := hi.jump.trans_le (Nat.mul_le_mul (show 18*(t-z) ≤ 18*z by omega)
    (show a i-a (i-1) ≤ modulus i by omega))
  exact lt_of_not_ge fun ha =>
    hh.not_ge ((ht.rough_limit hw hx.le (by omega) hr hs he hg ha).trans (term_mono hy))

theorem FirstTie.rough_jump (ht : FirstTie n z (2*z) (3*q)) (hw : RoughWindow z k L h)
    (hp : q.Prime) (hz : 8838*8838 ≤ z) (hu : 2*z ≤ q)
    (hd : Q 2 (3*q) < Q 2 z) (hv : 2*((2*z+2)/3) ≤ t) (hl : 2*t ≤ 3*z) :
    ∃ i, RestJump z t i ∧
      (ShiftTriple i ∨ ∃ r s, r.Prime ∧ s.Prime ∧ r < s ∧ i=r*s ∧
        r < 3*2^(14*h) ∧ Q r (s-1) < Q r s) ∧
      ∀ v, 3*z ≤ v → v < 3*q → Q 2 z < Q 2 v ∧
        (¬ Earlier n → 2^(stepGain k L)*Q 2 i^(13*h+1) <
          (72*bothBounds n 2 i (Q 2 i) (v-i))^(13*h+1)) := by
  obtain ⟨i,hi,_,hr⟩ := ht.smooth_return hw.toStepWindow hp hz hu hd
    (by
      have hh := hw.fits
      have hm := hw.toStepWindow.depth
      have hc : 2 ≤ 2^(14*h) := Nat.pow_le_pow_right (by decide : 0 < 2)
        (by omega : 1 ≤ 14*h)
      have := Nat.mul_le_mul_left (3*2^stepCut k L h) hc
      omega) hv hl
  refine ⟨i,hi,?_,hr⟩
  rcases hi.shape with ⟨r,s,hp',hs,hg,he,hh⟩ | hh
  · exact .inr ⟨r,s,hp',hs,hg,he,ht.rough_bit hw hi hl hp' hs he hg.le,hh⟩
  exact .inl hh

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.rough_limit
#print axioms A211384Rounding.LastFall.FirstTie.rough_bit
#print axioms A211384Rounding.LastFall.FirstTie.rough_jump
