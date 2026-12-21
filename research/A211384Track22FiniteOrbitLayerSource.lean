import A211384Track22FiniteOrbitLayerShift

/-!
# An exceptional factor must draw on a growing divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_layer_source (r k : ℕ) (hr : 0<r) :
    ∃ w, ∀ n x q, Prior n → w ≤ r*x → IsPrime q → 2*r ≤ q → q*x < n →
      ∃ u, k<u ∧ u∣x ∧ 1<originPiece q (a (r*x)) u ∧ 1<multiplier (q*u) := by
  obtain ⟨w,hw⟩ := orbit_layer_excess 1 r (Nat.factorial k) hr (Nat.factorial_pos k)
  refine ⟨w+1,?_⟩
  intro n x q h hx hq ht hn
  have hu : 0<x := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  have hh := hw n x q h (by omega) ht hn
  obtain ⟨u,hv,hd,hf,he⟩ := orbit_source_force hq (Nat.factorial_pos k) hu
    (Nat.dvd_mul_left x r) (Nat.lt_two_pow_self (n:=x)) (by omega : 0<1)
    (by rw [one_pow]; exact hh)
  have hl : k<u := Nat.lt_of_not_ge fun hle => hf (Nat.dvd_factorial hv hle)
  have hp := Nat.zero_lt_of_lt hq.large
  have hi := origin_piece_pos hp hv (a (r*x))
  have hs : 1<originPiece q (a (r*x)) u := by
    by_contra! hle
    exact he (by rw [show originPiece q (a (r*x)) u = 1 by omega])
  have ht' : 0<multiplier (q*u) := Nat.pos_of_mul_pos_right
    (by rw [multiplier_eq (Nat.mul_pos hp hv)]; exact positive (Nat.mul_pos hp hv) :
      0<multiplier (q*u)*modulus (q*u))
  exact ⟨u,hl,hd,hs,Nat.lt_of_lt_of_le hs
    (Nat.le_of_dvd ht' (Nat.gcd_dvd_right _ _))⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_layer_source
