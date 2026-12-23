import A211384Track22RecoverGridBill

/-!
# The complete drop crosses at most one multiple of a sufficiently large divisor
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem final_residue (hk : k ∣ r) (hd : r < u) (hl : u ≤ v)
    (hb : v-r < b) (hg : b ≤ k) :
    r = u-u%k ∧ u%k = u-r ∧ v%k = v-r ∧
    0 < u%k ∧ u%k ≤ v%k ∧ v%k < b := by
  have hh (t : ℕ) (ht : u ≤ t) (hv : t ≤ v) : t%k=t-r := by
    calc
      _ = ((t-r)+r)%k := by rw [Nat.sub_add_cancel (by omega)]
      _ = t-r := by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hk,Nat.add_zero,
        Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
  have h₁ := hh u le_rfl hl
  have h₂ := hh v hl le_rfl
  omega

theorem FirstTilt.split_grid (h : FirstTilt n z (2*z) y) (hy : 3*z < y)
    (hq : q ≤ z) (hm : modulus y ≤ b*a q) (hk : k ∣ Q 2 y) :
    k < b ∨
    (Q 2 y = Q 2 z-Q 2 z%k ∧ Q 2 z%k = dropAt z y ∧
      Q 2 (y-1)%k = Q 2 (y-1)-Q 2 y ∧ 0 < Q 2 z%k ∧
      Q 2 z%k ≤ Q 2 (y-1)%k ∧ Q 2 (y-1)%k < b) := by
  obtain ⟨_,hd,hj,_⟩ := h.binary hy
  exact (lt_or_ge k b).imp_right
    (final_residue hk hd hj (h.full_charge hy hq hm).1)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.final_residue
#print axioms A211384Rounding.LastFall.FirstTilt.split_grid
