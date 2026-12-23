import A211384Track22RecoverPacking

/-!
# A uniform cutoff for the loss from separated intervals
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem absorb_power (hp : 2 ≤ p) (hf : p^(stages k+1) ≤ 2*w)
    (hj : j ≤ 15) (hh : k*16 ≤ (stages k+1)*j)
    (hc : 2^(j+1)*(4413*3^k)^16 ≤ w^(15-j)) :
    2*(4413*(3*p)^k)^16 ≤ w^15 := by
  have he : p^(k*16) ≤ (2*w)^j := (Nat.pow_le_pow_right (by omega : 0 < p) hh).trans
    (by rw [Nat.pow_mul];exact Nat.pow_le_pow_left hf j)
  have ht := Nat.mul_le_mul_left (2*(4413*3^k)^16) he
  rw [Nat.mul_pow 2 w] at ht
  rw [Nat.mul_pow 3 p,←Nat.mul_assoc,Nat.mul_pow (4413*3^k),←Nat.pow_mul p,
    ←Nat.mul_assoc]
  refine ht.trans ?_
  have hu := Nat.mul_le_mul_right (w^j) hc
  rw [←Nat.pow_add,Nat.sub_add_cancel hj,Nat.pow_succ 2 j] at hu
  rw [←Nat.mul_assoc, Nat.mul_right_comm 2,Nat.mul_comm 2 (2^j)]
  exact hu

theorem size_price (hp : 2 ≤ p) (hf : p^(stages k+1) ≤ 2*w)
    (hj : j ≤ 15) (hh : k*16 ≤ (stages k+1)*j)
    (hw : 2^37 ≤ w) (hc : 2^(j+1)*(4413*3^k)^16 ≤ (2^37)^(15-j)) :
    2*(4413*(3*p)^k)^16 ≤ w^15 :=
  absorb_power hp hf hj hh (hc.trans (Nat.pow_le_pow_left hw _))

theorem size_large (hk : 9 ≤ k) :
    k*16 ≤ (stages k+1)*4 ∧
    2^5*(4413*3^k)^16 ≤ (2^stages k)^11 := by
  induction k,hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    rw [stages_succ]
    refine ⟨by omega,?_⟩
    rw [Nat.pow_succ 3 k,←Nat.mul_assoc 4413,Nat.mul_pow (4413*3^k),
      ←Nat.mul_assoc,Nat.pow_add 2 (stages k),Nat.mul_pow (2^stages k)]
    exact Nat.mul_le_mul ih.2 ((by decide +kernel : 3^16 ≤ (2^10)^11).trans
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega : 10 ≤ k+1)) _))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.absorb_power
#print axioms A211384Rounding.LastFall.size_price
#print axioms A211384Rounding.LastFall.size_large
