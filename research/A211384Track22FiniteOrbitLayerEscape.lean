import A211384Track22FiniteOrbitLayerAlternative

/-!
# Arbitrarily long divisibility chains outside every fixed prefix
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitLayerOutside (q z m : ℕ) := a z * a (q*Nat.factorial m)

theorem orbit_layer_outside (hq : 0<q) {z : ℕ} (hi : 0< i)
    (he : 1<originPiece q (orbitLayerOutside q z m) i) :
    m< i ∧ 1<originPiece q (a z) i ∧ 1<multiplier (q*i) := by
  refine ⟨?_,lt_of_lt_of_le he (Nat.le_of_dvd (origin_piece_pos hq hi (a z))
    (origin_piece_drop hq hi (Nat.dvd_mul_right ..))),lt_of_lt_of_le he
    (Nat.le_of_dvd (mul_pos_of_step (Nat.mul_pos hq hi)) (Nat.gcd_dvd_right ..))⟩
  by_contra! hm
  have ht : a (q*i)∣orbitLayerOutside q z m :=
    Nat.dvd_trans (divides (Nat.mul_dvd_mul_left q (Nat.dvd_factorial hi hm)))
      (Nat.dvd_mul_left ..)
  exact Nat.not_le_of_lt he (Nat.le_of_dvd (by decide) (origin_piece_zero hq hi ht 1))

theorem orbit_layer_escape (r b k m : ℕ) (hr : 0<r) :
    ∃ w, ∀ n x q, Prior n → w ≤ r*x → IsPrime q → 2*r ≤ q → q*x < n →
    (∃ i, 0< i ∧ i∣x ∧ b<originPiece q (orbitLayerOutside q (r*x) m) i) ∨
    (∃ t, IsPrime t ∧ t≤b ∧
      orbitLayerRun q (orbitLayerOutside q (r*x) m) t
        ((Nat.factorial b).factorization t) (k+1) x) := by
  obtain ⟨w,hw⟩ := orbit_layer_shift ((Nat.factorial b)^k) r (Nat.factorial m)
    hr (Nat.factorial_pos _)
  refine ⟨w+1,?_⟩
  intro n x q h hx hq hl hn
  have hz : 0<r*x := by omega
  have hu := Nat.pos_of_mul_pos_left hz
  have hp := Nat.zero_lt_of_lt hq.large
  have hv := positive (Nat.mul_pos hp (Nat.factorial_pos m))
  apply orbit_layer_alternative hq hu
    (Nat.dvd_trans (divides (Nat.dvd_mul_left x r)) (Nat.dvd_mul_right ..))
    (Nat.mul_pos (positive hz) hv)
  rw [Nat.mul_comm (a (r*x)),←Nat.mul_assoc,←residual_spec (positive (Nat.mul_pos hp hu))]
  exact fun he => Nat.not_le_of_lt (hw n x q h (by omega) hl hn)
    (Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos (Nat.factorial_pos _)) hv) he)

end A211384Rounding
#print axioms A211384Rounding.orbit_layer_outside
#print axioms A211384Rounding.orbit_layer_escape
