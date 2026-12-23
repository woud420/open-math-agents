import A211384Track22RecoverGridFour

/-!
# Additive costs from three distinct intervals at a single comparison
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.three_intervals (h : FirstTilt n z (2*z) y) (hy : 3*z < y)
    (hb : 1 < b) (hl : b ≤ z) (hu : 2*z ≤ u) (hv : 3*b ≤ v)
    (ht : u*v < n*b) :
    (a u-a (2*z))*a v +
      (dropAt z y*a z + Q 2 y*(a z-a b))*a y +
      (a n-a (n-1))*a b ≤ a (2*z)*(a y-a v) := by
  obtain ⟨hn,hd,_⟩ := h.binary hy
  have hh := h.previous hb (by omega : 2*b ≤ u) hv (by omega : n-1 < n)
    (by rwa [Nat.sub_add_cancel (by omega)])
  have ht₁ := Nat.mul_le_mul_right (a v) (term_mono hu)
  have ht₂ := Nat.mul_le_mul_right (a b) (term_mono (Nat.sub_le n 1))
  have ht₃ := Nat.mul_le_mul_left (Q 2 y) (term_mono hl)
  have ht₄ := Nat.mul_le_mul_right (a z) hd.le
  have he : (dropAt z y*a z + Q 2 y*(a z-a b))*a y + a n*a b = a (2*z)*a y := by
    rw [hn,←quot 2 y,Nat.mul_right_comm (Q 2 y) (a y),←Nat.add_mul,←quot 2 z,
      dropAt,Nat.sub_mul,Nat.mul_sub]
    congr 1
    omega
  rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_sub (a (2*z))]
  omega

theorem FirstTilt.joint_budget (h : FirstTilt n z (2*z) y) (hy : 3*z < y)
    (hb : 1 < b) (hl : b ≤ z) (hu : 2*z ≤ u) (hv : 3*b ≤ v)
    (hs : v ≤ y) (ht : u*v < n*b) (he : ¬Earlier n) :
    accumulated (fee n) (2*z) (u-2*z)*a v +
      (dropAt z y*a z + Q 2 y*accumulated (fee n) b (z-b))*a y +
      (a n-a (n-1))*a b ≤ a (2*z)*accumulated modulus v (y-v) := by
  have h₁ := prefix_fee he (2*z) (u-2*z)
  have h₂ := prefix_fee he b (z-b)
  have h₃ := prefix_greedy (by omega : 2 ≤ v) (y-v)
  rw [Nat.add_sub_of_le hu] at h₁
  rw [Nat.add_sub_of_le hl] at h₂
  rw [Nat.add_sub_of_le hs] at h₃
  refine le_trans ?_ ((h.three_intervals hy hb hl hu hv ht).trans
    (Nat.mul_le_mul_left _ (by omega)))
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _))) _

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.three_intervals
#print axioms A211384Rounding.LastFall.FirstTilt.joint_budget
