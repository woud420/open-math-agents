import A211384Track22FiniteRungPattern

/-!
# At least three times the cutoff exponent plus one primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.rung_triple (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p)
    (hk : 0<k) (hb : RungEarly p z k b) (hb' : 0<b)
    (hm : 9*multiplier (p*q*z)^2*b≤a (Nat.sqrt z)^2) :
    RungPack z p k (3*k) := by
  have hv : 3*k-1+1=3*k := by omega
  have ht : (9*multiplier (p*q*z)^2*b)^k≤a (Nat.sqrt z)^(3*k-1) := by
    apply Nat.le_trans (Nat.pow_le_pow_left hm k)
    rw [←Nat.pow_mul]
    exact Nat.pow_le_pow_right (positive (Nat.sqrt_pos.mpr (by omega))) (by omega)
  have hh' := h.rung_pattern (m:=3*k-1) hz hs hf hh hp hk hb hb' (by
    rw [hv,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ ht)
  rwa [hv] at hh'

theorem Peak.rung_triple_clear (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hp : 3≤p)
    (hk : 0<k) (hl : ∀ r∈z.primeFactors, r=p ∨ p^k<r)
    (hm : 3*multiplier (p*q*z)≤a (Nat.sqrt z)) :
    RungPack z p k (3*k) := by
  apply h.rung_triple hz hs hf hh hp hk (b:=1) _ (by decide)
  · rw [Nat.mul_one,show 9=3^2 by decide,←Nat.mul_pow]
    exact Nat.pow_le_pow_left hm _
  intro r hr ht hn
  exact False.elim (Nat.not_lt_of_ge ht ((hl r hr).resolve_left hn))

end A211384Rounding
#print axioms A211384Rounding.Peak.rung_triple
#print axioms A211384Rounding.Peak.rung_triple_clear
