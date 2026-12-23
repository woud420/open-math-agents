import A211384Track22RecoverOddSlice

/-!
# Transferring a jump at a multiple of 105 below one sixth of the index
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem EarlierSquares.shift (hs : EarlierSquares w) (h : Prior n) (hn : w < n)
    (hw : (2^128)^4 ≤ w) (ht : 0 < t) (hu : w < 105*t) (hl : 105*t ≤ 2*w)
    (he : (35*t).primeFactors.erase 3 = {7,5})
    (hm : a w*a w < 2*w*modulus (105*t)) :
    ∃ p x, 5*t < p*x ∧ 4*(p*x) ≤ 30*t+6 ∧ TieLeast p (p*x) ∧
      a (5*t)^2 < 8*w^4*(a (p*x)-a (p*x-1)) := by
  let i := (15*t+3)/4
  have hi : 15*t ≤ 4*i := by unfold i;omega
  have hv : 4*i ≤ 15*t+3 := by unfold i;omega
  have hg := hs.near h ht hl hn hi (by omega) he hm
  have hk := close_power h (by omega : 5*t < n) hw (by
    have h₁ := Nat.le_mul_of_pos_right (5*t) (by omega : 0 < 5*t)
    have h₂ := Nat.le_mul_of_pos_right (5*t*(5*t)) (by omega : 0 < 5*t)
    have h₃ := Nat.le_mul_of_pos_right (5*t*(5*t)*(5*t)) (by omega : 0 < 5*t)
    omega)
  have hc : 2*(2*w)^3 ≤ a (5*t) := by
    apply le_trans _ hk
    rw [Nat.mul_pow,Nat.pow_succ w 3,Nat.mul_left_comm]
    have := Nat.mul_le_mul_left (w^3) (show 2 ≤ w by omega)
    omega
  obtain ⟨j,hj,hy,hz⟩ := short_pigeon (by omega : 0<w) hc (by omega : 5*t ≤ 2*i)
    (by omega) hg
  rw [show w*(2*w)^3=8*w^4 by ring] at hz
  obtain ⟨p,x,rfl,hp⟩ := tie_least_exists (show 1<j by omega)
  exact ⟨p,x,hj,by omega,hp,hz⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.EarlierSquares.shift
