import A211384Track22FiniteGreedyOriginWideAcross

/-!
# Three base jumps pay for seven predecessor factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_wide_boost (h : Peak p p z) (hz : 200≤z) (hp : 23≤p) :
    a z^2≤a (z-1)^2*Q 2 (2*(z-1)) := by
  have h₂ := h.origin_wide_round hz hp (by decide : 2≤2) (by decide)
  have h₃ := h.origin_wide_round hz hp (by decide : 2≤3) (by decide)
  have hu := Nat.mul_le_mul h₂.le h₃.le
  apply Nat.le_of_mul_le_mul_right _
    (positive (by omega : 0<(2+1)*(z-1)))
  apply Nat.le_of_mul_le_mul_right _
    (positive (by omega : 0<2*(z-1)))
  rw [Nat.mul_right_comm (a (z-1)^2*_),Nat.mul_assoc _ (Q ..),quot,
    ←Nat.mul_assoc 2 2,show 2*2=3+1 by decide,Nat.pow_two,Nat.pow_two]
  exact le_trans (le_of_eq (by rw [show 2+1=3 by decide];ac_rfl))
    (le_trans hu (le_of_eq (by ac_rfl)))

theorem Peak.origin_wide_min (h : Peak p p z) (hz : 200≤z) (hp : 23≤p)
    (ha : a (z-1)^3<36*a z)
    (f : Nat → Nat) (hu : ∀ i∈z.primeFactors,0<f i)
    (he : 2*(∏ i∈z.primeFactors,f i)+5≤p) :
    (∏ i∈z.primeFactors,Q (f i) (z-1))*a (z-1)^7<36^3*a (p*z) := by
  have hy := positive (by omega : 0<z-1)
  have h₁ := h.origin_wide_across (by omega) f hu he
  have h₂ := h.origin_wide_boost hz hp
  have h₃ : a (z-1)^7≤36^3*(Q 2 (2*(z-1))*a z) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=2) hy)
    calc
      _ = (a (z-1)^3)^3 := by ring
      _ ≤ (36*a z)^3 := Nat.pow_le_pow_left ha.le _
      _ = 36^3*(a z^2*a z) := by ring
      _ ≤ 36^3*((a (z-1)^2*Q 2 (2*(z-1)))*a z) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ h₂)
      _ = _ := by ring
  have h₄ := lt_of_le_of_lt (Nat.mul_le_mul_right (a z) h₁) h.origin_short_loss
  apply Nat.lt_of_mul_lt_mul_right (a:=a (p*z))
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₃))
  exact lt_of_eq_of_lt (by ac_rfl)
    (lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left h₄ (by decide : 0<36^3)) (by ring))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_wide_boost
#print axioms A211384Rounding.Peak.origin_wide_min
