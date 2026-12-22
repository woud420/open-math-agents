import A211384Track22FinitePowerBalanceSupply

/-!
# Descent with a free intermediate divisor

For x dividing d dividing n, use k=a(d)/a(x) and compare with
y dividing n−1. In the central case the increment divides k.
It therefore divides consecutive terms, forcing it to be one.
-/

namespace A211384Rounding.PowerLoss

variable {n x y z j k H r D : ℕ}

theorem opposite_one (hn : a n = a (n-1)+1) (hx : x ∣ n) (hy : y ∣ n-1)
    (hd : D ∣ a x) (ht : D ∣ a y) : D = 1 := by
  have hu := Nat.dvd_trans hd (divides hx)
  rw [hn] at hu
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right (Nat.dvd_trans ht
    (divides hy))).mpr hu)

theorem descent_at_scale (h₀ : 1 < n) (hn : a n = a (n-1)+1)
    (hx : j*x ∣ n) (hy : y ∣ n-1) (hz : z < x)
    (ht : j*x < y) (hl : 26 ≤ y) (hc : ¬ y.Prime)
    (hk : k = Q j x) (he : D = a y-a (j*x))
    (hs : a n / a x = a z*H+r)
    (hu : H*D*(D+k*(a x-a z)) < k*(D*r+k)+a y)
    (hd : k*(D*r+k) < H*D*(D+k*(a x-a z))+a y) :
    Earlier n := by
  have hb := strict_index ht
  have hj := Nat.pos_of_mul_pos_right (Nat.pos_of_dvd_of_pos hx (by omega : 0 < n))
  have ha : k*a x = a (j*x) := by rw [hk,quot]
  have b := opposite_of_step hn (Nat.dvd_trans (Nat.dvd_mul_left ..) hx) hy hz
    (k:=k) (by rw [hk];exact q_pos hj (by omega)) (by rwa [ha]) hs
  have h := b.near (Nat.one_dvd _) (Nat.one_dvd _)
  rw [ha,← he,show a (j*x)+D = a y by omega,Nat.one_mul] at h
  have h₁ := Nat.dvd_trans (h hu hd) (show k ∣ a (j*x) from ⟨a x,ha.symm⟩)
  have h₂ := opposite_one hn hx hy h₁ (show D ∣ a y by
    rw [show a y = a (j*x)+D by omega]
    exact Nat.dvd_add h₁ (Nat.dvd_refl _))
  have h₃ := gap ht.le
  have h₄ := Nat.le_of_dvd (by omega : 0 < n-1) hy
  refine ⟨y,by omega,by omega,hc,by omega,by omega,?_⟩
  rw [← a_eq,← a_eq,show y-1 = j*x by omega]
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.descent_at_scale
