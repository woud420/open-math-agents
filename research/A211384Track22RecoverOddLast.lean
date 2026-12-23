import A211384Track22RecoverOddStep

/-!
# The remaining triple and a single earlier product comparison
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem last_mod (ht : 0 < t) (he : (35*t).primeFactors.erase 3 = {7,5}) :
    modulus (105*t)*a (5*t)*a (7*t) ≤ a (15*t)*a (21*t)*a (35*t) := by
  simpa only [←Nat.mul_assoc] using
    triple_mod threePrime (by decide : 0 < 5) (by decide : 0 < 7) (by decide) ht
      (by rwa [←Nat.mul_assoc] : (5*(7*t)).primeFactors.erase 3 = {7,5})

theorem last_match (ht : 0 < t) (he : (35*t).primeFactors.erase 3 = {7,5})
    (hl : 105*t ≤ 2*w) (hd : a (15*t)*a (21*t) ≤ a w*a (7*t)) :
    modulus (105*t)*a (5*t) ≤ a w*a w := by
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0 < 7*t))
  refine (last_mod ht he).trans ((Nat.mul_le_mul hd
    (term_mono (by omega : 35*t ≤ w))).trans ?_)
  exact le_of_eq (by ac_rfl)

theorem last_paid (ht : 0 < t) (he : (35*t).primeFactors.erase 3 = {7,5})
    (h : Prior n) (hl : 105*t ≤ 2*w) (hu : w < 105*t) (hw : 2^68 ≤ w) (hn : w < n)
    (hd : a (15*t)*a (21*t) ≤ a w*a (7*t)) :
    2*w*modulus (105*t) ≤ a w*a w := by
  have hg := close_size (by decide : 3 ≤ 5) ht (by decide : 7 < 3*5)
  have hb := close_term h hn hw (by omega : 5*t ≤ w) (by omega)
  rw [Nat.mul_comm (2*w)]
  exact (Nat.mul_le_mul_left _ hb).trans (last_match ht he hl hd)

theorem last_tilt (ht : 0 < t) (hl : 105*t ≤ 2*w)
    (hd : a w*a (7*t) < a (15*t)*a (21*t)) : Tilt w (7*t) (15*t) (21*t) := by
  refine ⟨by omega,by omega,by omega,?_,hd⟩
  rw [show 15*t*(21*t) = 45*t*(7*t) by ring]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.last_mod
#print axioms A211384Rounding.LastFall.last_match
#print axioms A211384Rounding.LastFall.last_paid
#print axioms A211384Rounding.LastFall.last_tilt
