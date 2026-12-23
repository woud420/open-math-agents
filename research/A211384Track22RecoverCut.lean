import A211384Track22RecoverSize

/-!
# Uniform modulus bound with no assumption on the number of separated primes
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem size_final (hp : 2 ≤ p) (hf : p^(stages k+1) ≤ 2*w) (hw : 2^37 ≤ w) :
    2*(4413*(3*p)^k)^16 ≤ w^15 := by
  by_cases hk : 9 ≤ k
  · obtain ⟨hh,hc⟩ := size_large hk
    have ht := (Nat.pow_le_pow_left hp (stages k+1)).trans hf
    rw [Nat.pow_succ'] at ht
    have he := Nat.le_of_mul_le_mul_left ht (by decide)
    exact absorb_power hp hf (by decide : 4 ≤ 15) hh (hc.trans (Nat.pow_le_pow_left he _))
  interval_cases k
  · exact size_price hp hf (by decide : 0 ≤ 15) (by decide) hw (by decide +kernel)
  · exact size_price hp hf (by decide : 8 ≤ 15) (by decide) hw (by decide +kernel)
  · exact size_price hp hf (by decide : 8 ≤ 15) (by decide) hw (by decide +kernel)
  · exact size_price hp hf (by decide : 7 ≤ 15) (by decide) hw (by decide +kernel)
  · exact size_price hp hf (by decide : 6 ≤ 15) (by decide) hw (by decide +kernel)
  · exact size_price hp hf (by decide : 5 ≤ 15) (by decide) hw (by decide +kernel)
  · exact size_price hp hf (by decide : 5 ≤ 15) (by decide) hw (by decide +kernel)
  · exact size_price hp hf (by decide : 4 ≤ 15) (by decide) hw (by decide +kernel)
  · exact size_price hp hf (by decide : 4 ≤ 15) (by decide) hw (by decide +kernel)

theorem apart_reduce (hw : 0 < w) (he : (w+1470)^16*u ≤ c^16*y)
    (hu : 2*c^16 ≤ w^15) : 2*w*u ≤ y := by
  have hg := Nat.mul_le_mul_left 2 he
  rw [←Nat.mul_assoc 2 (c^16)] at hg
  have ht := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right u
    (Nat.pow_le_pow_left (Nat.le_add_right w 1470) 16))
  have hk := (ht.trans hg).trans (Nat.mul_le_mul_right y hu)
  rw [show w^16=w^15*w from Nat.pow_succ w 15, Nat.mul_assoc (w^15),
    Nat.mul_left_comm 2] at hk
  have hs := Nat.le_of_mul_le_mul_left hk (Nat.pow_pos hw)
  rwa [←Nat.mul_assoc] at hs

theorem apart_bound (h : Prior n) (hc : TieLeast p (p*x)) (hx : 0 < x)
    (hy : p*x ≤ 2*w) (hw : 2^37 ≤ w) (hn : w < n) (ha : Apart p x) :
    2*w*modulus (p*x) ≤ a w*a w := by
  have hp := hc.1.large
  have hh := Nat.mul_le_mul_right x (show 2 ≤ p by omega)
  have hu := size_final hp ((apart_floor hc hx ha).trans hy) hw
  have he := gap_divisors h hc hx (by omega) hn ha
  have hs := apart_reduce (by omega : 0 < w) he hu
  apply (Nat.mul_le_mul_left (2*w) (orbit_shares_bound hc.1 hx)).trans
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul hs (term_mono (by omega))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.size_final
#print axioms A211384Rounding.LastFall.apart_bound
#print axioms A211384Rounding.LastFall.apart_reduce
