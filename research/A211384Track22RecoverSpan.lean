import A211384Track22ActualNeighborFinish

/-!
# Growth between two multiples inside an arbitrary interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem aligned_growth (hx : d ∣ x) (hy : d ∣ y) (ht : x < y) :
    a x+a d ≤ a y := by
  have h := strict_index ht
  have hh := Nat.dvd_sub (divides hy) (divides hx)
  have := Nat.le_of_dvd (by omega : 0 < a y-a x) hh
  omega

theorem interval_multiple_growth (hd : 0 < d) (hw : 2*d ≤ w+1) (x : ℕ) :
    a x+a d+(w-d) ≤ a (x+w) := by
  let r := (d-x%d)%d
  have hr := Nat.mod_lt (d-x%d) hd
  have hs := Nat.mod_lt x hd
  have ht : d ∣ x+r := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod]
    have he : (x%d + (d-x%d))%d = 0 := by rw [Nat.add_sub_of_le hs.le,Nat.mod_self]
    unfold r
    rwa [Nat.mod_mod,Nat.add_mod_mod]
  have hu : r < d := hr
  have he := aligned_growth ht (Nat.dvd_add ht (dvd_refl d))
    (show x+r < x+r+d by omega)
  have hl := gap (show x ≤ x+r by omega)
  have hh := gap (show x+r+d ≤ x+w by omega)
  omega

theorem block_floor (hd : 0 < d) (k : ℕ) : k*a d ≤ a (k*d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact le_trans (Nat.add_le_add_right ih _) (aligned_growth (Nat.dvd_mul_left ..)
      (Nat.dvd_add (Nat.dvd_mul_left ..) (dvd_refl _)) (by omega))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.aligned_growth
#print axioms A211384Rounding.LastFall.interval_multiple_growth
#print axioms A211384Rounding.LastFall.block_floor
