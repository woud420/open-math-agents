import A211384Track22RecoverThirdChoice

/-!
# A large jump takes a positive fraction of the whole term
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem third_fraction (hb : 7*Q 2 (z-1) < 6*Q 2 z) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : 147 ≤ Q 2 z) :
    8*a (2*z-2) < 7*a (2*z-1) := by
  have hc := Nat.mul_le_mul_right (a z) (six_price hp).2
  rw [pitch (by decide : 1 < 2) hp.pos] at hc
  have hg := step_le (show 3 ≤ 2*z by omega)
  have hm := Nat.mul_le_mul_left (Q 2 (z-1)) (term_mono (show z-1 ≤ z by omega))
  rw [quot,show 2*(z-1)=2*z-2 by omega] at hm
  have hd := Nat.mul_lt_mul_of_pos_right (show 8*Q 2 (z-1)+21 < 7*Q 2 z by omega)
    (positive hp.pos)
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc 7,quot] at hd
  omega

theorem multiplier_less (hi : 3 ≤ i)
    (hk : (k+1)*a (i-1) < k*a i) : multiplier i ≤ k := by
  have hm := multiplier_eq (show 0 < i by omega)
  have hs := step_le hi
  by_contra! he
  have hl := Nat.mul_le_mul_right (modulus i) (show k+1 ≤ multiplier i by omega)
  rw [hm] at hl
  have hg := Nat.mul_le_mul_left (k+1) hs
  rw [Nat.mul_add,Nat.add_mul k 1 (a i),Nat.one_mul] at hg
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.third_fraction
#print axioms A211384Rounding.LastFall.multiplier_less
