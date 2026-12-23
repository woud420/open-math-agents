import A211384Track22ActualShiftSmall

/-!
# A fall before half the endpoint for odd rows and the binary residue class one
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem replay_factor (hb : Prior (p*y)) (hp : IsPrime p) (hz : 1 < z)
    (hc : c ≤ Q p z) (hh : Q p (y-1) < c)
    (hv : 1 < v) (ho : p ≠ 2 ∨ ¬2 ∣ v)
    (ht : v*((p+2)*z) < y) (hd : v ∣ y-1) :
    ∃ j, y ≤ v*(j + (if p=2 then 2 else 1)*z) ∧ v*j < y ∧
      ¬j.Prime ∧ Q p j < c ∧ c ≤ Q p (j-1) ∧
      a z < a j-a (j-1) ∧ a z < modulus j := by
  let x := (y-1)/v
  have hx : (p+2)*z ≤ x := (Nat.le_div_iff_mul_le (by omega : 0 < v)).mpr
    (by rw [Nat.mul_comm];omega)
  have he : v*x = y-1 := Nat.mul_div_cancel' hd
  have hg := (Nat.mul_le_mul_right z (show 3 ≤ p+2 by have := hp.large;omega)).trans hx
  have hy := lt_index hv (show 0 < x by omega)
  have hl := hb.scale hp (by omega : 1 < x) (by omega : 0 < v) ho
    (Nat.mul_lt_mul_of_pos_left (by omega : v*x < y) (by have := hp.large;omega))
  rw [he] at hl
  obtain ⟨j,hj,g,hi,hw⟩ := replay_exit hb hp hz hc hg (by omega) (hl.trans_lt hh)
  rw [Nat.add_mul] at hx
  have hf := hw 1 (by decide) (.inr (by decide)) (by
    rw [Nat.one_mul]
    split at hi <;> omega)
  rw [Nat.one_mul] at hf
  have ht' := Nat.mul_lt_mul_of_pos_left hi (by omega : 0 < v)
  have hv' := Nat.mul_le_mul_left v g.upto
  refine ⟨j,by omega,by omega,?_,g.low _ le_rfl g.upto,g.high,hf⟩
  intro hl'
  have := prime_step (prime_iff.mpr hl') (by omega)
  have := positive (show 0 < z by omega)
  omega

theorem ternary_middle (h : Peak 3 q z) (hp : z.Prime) (hz : 175 ≤ z)
    (hq : 11 ≤ q) (hd : Q 3 (q*z) < c) (hc : c ≤ Q 3 z) :
    ∃ j, q*z ≤ 2*(j+z) ∧ 2*j < q*z ∧ ¬j.Prime ∧
      Q 3 j < c ∧ c ≤ Q 3 (j-1) ∧ a z < a j-a (j-1) ∧ a z < modulus j := by
  have hb := h.before
  rw [Nat.mul_assoc] at hb
  have hi := explicit_endpoint_three h hp hz (by omega)
  have hh := Nat.mul_le_mul_right z hq
  have hv := ((prime_iff.mp h.pair.right).eq_two_or_odd).resolve_left (by omega)
  have hw := hp.eq_two_or_odd.resolve_left (by omega)
  have ht : 2 ∣ q*z-1 := by
    have ho := Nat.mul_mod q z 2
    rw [hv,hw] at ho
    omega
  simpa using replay_factor hb h.pair.left h.base hc (hi.trans_lt hd)
    (v:=2) (by decide) (.inl (by decide)) (by omega) ht

theorem binary_middle (h : Peak 2 q z) (hp : z.Prime) (hz : 313 ≤ z)
    (hq : 13 ≤ q) (hd : Q 2 (q*z) < c) (hc : c ≤ Q 2 z)
    (ht : 3 ∣ q*z-1) :
    ∃ j, q*z ≤ 3*(j+2*z) ∧ 3*j < q*z ∧ ¬j.Prime ∧
      Q 2 j < c ∧ c ≤ Q 2 (j-1) ∧ a z < a j-a (j-1) ∧ a z < modulus j := by
  have hb := h.before
  rw [Nat.mul_assoc] at hb
  have hi := explicit_endpoint_two h hp hz (by omega)
  have hh := Nat.mul_le_mul_right z hq
  simpa using replay_factor hb h.pair.left h.base hc (hi.trans_lt hd)
    (v:=3) (by decide) (.inr (by decide)) (by omega) ht

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.replay_factor
#print axioms A211384Rounding.LastFall.ternary_middle
#print axioms A211384Rounding.LastFall.binary_middle
