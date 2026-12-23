import A211384Track22RecoverGate

/-!
# Rounding the same level at both adjacent indices
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem gate_lower (hp : 1 < p) (hi : 3 ≤ i) (hl : Q p i ≤ b) :
    Q p i ≤ gate p i b := by
  have ht := Nat.mul_le_mul_right (K p i) (Nat.div_le_div_right (c:=K p i) hl)
  rw [Nat.div_mul_cancel (pitch_dvd hp hi)] at ht
  exact ht

theorem gate_expand (hp : 1 < p) (hi : 4 ≤ i) (hl : Q p (i-1) ≤ b)
    (hu : b < Q p i) :
    gate p i b * a i ≤ gate p (i-1) b * a (i-1) + interiorGain p i := by
  have hh := Nat.mul_le_mul_right (a (i-1)) (gate_lower hp (by omega) hl)
  rw [quot] at hh
  have hg := (gate_iff hp (by omega)).mp hu
  rw [interiorGain]
  omega

theorem gate_fee (hp : 1 < p) (hi : 4 ≤ i) (hl : Q p (i-1) ≤ b)
    (hu : b < Q p i) (he : ¬ Earlier n) :
    gate p i b * (a (i-1)+fee n i) ≤ gate p (i-1) b * a (i-1) + interiorGain p i := by
  have hh := fee_bound he (i-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hh
  exact (Nat.mul_le_mul_left _ hh).trans (gate_expand hp hi hl hu)

theorem gate_price (hp : 1 < p) (hi : 4 ≤ i) (hl : Q p (i-1) ≤ b)
    (hu : b < Q p i) (he : ¬ Earlier n) :
    b%K p (i-1)*a (i-1) + gate p i b*fee n i ≤
      b%K p i*a (i-1) + interiorGain p i := by
  have ht := gate_fee hp hi hl hu he
  have hh (k : ℕ) : b%K p k*a (i-1)+gate p k b*a (i-1) = b*a (i-1) := by
    rw [←Nat.add_mul,gate,Nat.mul_comm (b / K p k),Nat.mod_add_div]
  rw [Nat.mul_add] at ht
  have h₁ := hh (i-1)
  have h₂ := hh i
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.gate_lower
#print axioms A211384Rounding.LastFall.gate_expand
#print axioms A211384Rounding.LastFall.gate_fee
#print axioms A211384Rounding.LastFall.gate_price
