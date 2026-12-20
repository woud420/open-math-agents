import A211384Track22FiniteRungThin

/-!
# One initial charge still leaves k plus one primes at the far end
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.rung_band_thin (h : Prior n) (hp : IsPrime r) (hx : 1<x)
    (hn : r*x≤n) (hs : SmallFour (r*x)) (hk : 0<k) (hr : r≤v)
    (ht : rungStretch r k≤r*v) (ha : a (r*x)=modulus (r*x))
    (hb : ∀ s∈x.primeFactors,s≤v → s≠r → a (r*(x/s))∣b*a x) (hb' : 0<b)
    (hm : a (r*x-1)^3<c*a (r*x)) (hc : c^k≤a (Nat.sqrt x)^(k-1))
    (hb'' : b≤a (r*x-1)) : RungPanel x v (rungStretch r k) k := by
  by_contra! hu
  have hl := h.rung_band_roots (m:=k-1) hp hx hn hs hk hr ht (by
    rwa [Nat.sub_add_cancel hk])
  rw [Nat.sub_add_cancel hk] at hl
  have hp' := hp.large
  have hi := Nat.le_of_dvd (Nat.mul_pos hb' (rung_band_positive (by omega : 0<r)))
    (rung_band_cover hp (by omega) ha hb)
  have hh' := Nat.mul_le_mul_right (a x) (Nat.le_trans hi (Nat.mul_le_mul_right _ hb''))
  rw [quot,Nat.mul_comm (a (r*x-1)),Nat.mul_assoc] at hh'
  have he := Nat.mul_le_mul_left (a (r*x-1)) (term_mono
    (by have := lt_index hp' (by omega : 0<x);omega : x≤r*x-1))
  rw [←Nat.pow_two] at he
  have hh := Nat.lt_of_lt_of_le hm (Nat.mul_le_mul_left _ (Nat.le_trans hh'
    (Nat.mul_le_mul_left _ he)))
  rw [Nat.pow_succ',←Nat.mul_assoc c] at hh
  have ht' := Nat.pow_lt_pow_left (Nat.lt_of_mul_lt_mul_right hh) (by omega : k≠0)
  rw [Nat.mul_comm c,Nat.mul_pow] at ht'
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ hc) hl) ht'

end A211384Rounding
#print axioms A211384Rounding.Prior.rung_band_thin
