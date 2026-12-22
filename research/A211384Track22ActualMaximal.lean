import A211384Track22ActualSeparation
import A211384Track22ActualFlat

/-!
# Lower bounds at the last doubling crossing
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem Boundary.cost (h : Boundary r t) (ht : 3 ≤ t) :
    a t ≤ Q 2 t * modulus t ∧ a t ≤ Q 2 t * (2*(a t-a (t-1))) := by
  have hl : Q 2 t+1 ≤ Q 2 (t-1) := h.drop
  have hu := crossing_limit (by decide : 0 < 2) ht hl (Nat.lt_succ_self _)
  have hv := crossing_step (by decide : 0 < 2) ht hl (Nat.lt_succ_self _)
  have hp := q_pos (by decide : 0 < 2) (by omega : 0 < t)
  constructor
  · obtain ⟨s,he⟩ := modulus_dvd ht
    rw [he,Nat.mul_comm] at hu
    rw [he,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (by have := Nat.lt_of_mul_lt_mul_right hu; omega)
  rw [←Nat.mul_assoc]
  exact (Nat.le_add_right _ _).trans (hv.trans
    (Nat.mul_le_mul_right _ (by omega : Q 2 t + 1 ≤ Q 2 t * 2)))

theorem Boundary.required (h : Boundary r t) (hd : 8 ≤ rank r)
    (hu : a t ≤ Q 2 t * u) : mass r ^ (rank r - 8) ≤ (2^35 * u) ^ rank r := by
  have hr := h.half
  have hp : 0 < mass r := mass_pos (by have := h.upto; omega)
  have ha := (term_mono (show r ≤ 2*t by omega)).trans ((quot 2 t).symm.le.trans
    (Nat.mul_le_mul_left _ hu))
  rw [←Nat.mul_assoc,←Nat.pow_two] at ha
  have hh : mass r ≤ Q 2 t ^ 2 * (2^35*u) := by
    rw [mass,Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ ha
  have hv := Nat.pow_le_pow_left hh (rank r)
  rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm 2,Nat.pow_mul] at hv
  have hl := Nat.pow_le_pow_left (h.low t le_rfl h.upto) 2
  rw [←Nat.pow_mul (mass r)] at hl
  have hs := hv.trans (Nat.mul_le_mul_right _ hl)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hp (n:=8))
  rw [←Nat.pow_add,Nat.add_sub_of_le hd]
  exact hs

theorem Boundary.minimum (h : Boundary r t) (g : Summit n r) (hn : 4096 ≤ n)
    (hu : a t ≤ Q 2 t * u) : 2^46 < u := by
  have hr := (g.large hn).1
  have hh := (g.spare hn (by omega : 0 < rank r - 8)).trans_le (h.required (by omega) hu)
  have hs : 8^(rank r-8) < 2^35 * u :=
    lt_of_not_ge fun he => hh.not_ge (Nat.pow_le_pow_left he _)
  have ht := (Nat.pow_le_pow_right (by decide : 0 < 8) (by omega : 27 ≤ rank r-8)).trans_lt hs
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.Boundary.cost
#print axioms A211384Rounding.LastFall.Boundary.required
#print axioms A211384Rounding.LastFall.Boundary.minimum
