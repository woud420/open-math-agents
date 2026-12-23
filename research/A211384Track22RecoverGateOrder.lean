import A211384Track22RecoverGatePair

/-!
# The change in residues required at a recovery
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem gate_slow (hp : 1 < p) (hi : 4 ≤ i) (hl : Q p (i-1) ≤ b)
    (hu : b < Q p i) (hs : interiorGain p i < a (i-1)) :
    b%K p (i-1) ≤ b%K p i := by
  have hv := gate_expand hp hi hl hu
  have hh := (Nat.mul_le_mul_left _ (term_mono (Nat.sub_le i 1))).trans hv
  have hd : gate p i b ≤ gate p (i-1) b := by
    by_contra! he
    have hh' := Nat.mul_le_mul_right (a (i-1)) (show gate p (i-1) b+1 ≤ gate p i b by omega)
    rw [Nat.add_mul,Nat.one_mul] at hh'
    omega
  unfold gate at hd
  rw [Nat.mul_comm,Nat.mul_comm (b / K p (i-1))] at hd
  have h₁ := Nat.mod_add_div b (K p (i-1))
  have h₂ := Nat.mod_add_div b (K p i)
  omega

theorem gate_move (hp : 1 < p) (hi : 4 ≤ i) (hl : Q p (i-1) ≤ b)
    (hu : b < Q p i) (he : ¬ Earlier n) :
    b%K p (i-1) < b%K p i ∨
      gate p i b * fee n i ≤ interiorGain p i := by
  by_cases hr : b%K p (i-1) < b%K p i
  · exact .inl hr
  have hs := Nat.mul_le_mul_right (a (i-1)) (le_of_not_gt hr)
  have := gate_price hp hi hl hu he
  exact .inr (by omega)

theorem gate_unit (hp : 1 < p) (hi : 4 ≤ i) (hl : Q p (i-1) ≤ b)
    (hu : b < Q p i) (hs : interiorGain p i < a (i-1))
    (hg : interiorGain p i < 2*gate p i b) (hr : b%K p i ≤ b%K p (i-1)) :
    Q p (i-1) = gate p i b ∧ a i = a (i-1)+1 := by
  have hh := gate_slow hp hi hl hu hs
  have hm := gate_lower hp (by omega) hl
  have hv : gate p (i-1) b = gate p i b := by
    unfold gate
    rw [Nat.mul_comm,Nat.mul_comm (b / K p i)]
    have h₁ := Nat.mod_add_div b (K p (i-1))
    have h₂ := Nat.mod_add_div b (K p i)
    omega
  rw [hv] at hm
  have hk := recover_gain hp (by omega) hm (gate_dvd p i b) ((gate_le p i b).trans_lt hu)
  constructor
  · by_contra! hx
    have := Nat.le_mul_of_pos_left (a (i-1)) (by omega : 0 < gate p i b-Q p (i-1))
    omega
  by_contra! hx
  have := gap (Nat.sub_le i 1)
  have ht := Nat.mul_le_mul_left (gate p i b) (by omega : 2 ≤ a i-a (i-1))
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.gate_slow
#print axioms A211384Rounding.LastFall.gate_move
#print axioms A211384Rounding.LastFall.gate_unit
