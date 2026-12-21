import A211384Track22FiniteOrbitLocalThird

/-!
# Lower bounds for doubling throughout a band with no divisibility condition on its endpoints
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_local_band (h : Peak p q z) (hi : 1≤ i)
    (hp : 32*(2*i)^2≤p) (hq : 32*(2*i)^2≤q) (hz : w<z)
    (hw : 8*(2*i)*(z-w)≤w) (hl : i*w≤d) (hu : d≤2*i*w) :
    a z^(i-1)≤a w^(i-1)*Q 2 d := by
  have h₀ := Nat.le_mul_of_pos_right (8*(2*i)) (by omega : 0<z-w)
  have h₁ := Nat.le_mul_of_pos_left w (by omega : 0< i)
  obtain ⟨c,hc,hc₁,hc₂⟩ := ceil_mul (by omega : 0<w) (by omega : 0<d)
  have hc₃ : c≤2*i := by
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_right (a:=w)
    rw [Nat.succ_mul]
    omega
  have ha : 8*((c+(i-1))*(c+(i-1)))≤32*(2*i)^2 := by
    rw [show 32*(2*i)^2=8*((4*i)*(4*i)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  have hh := h.orbit_local_power hc (le_trans ha hp) (le_trans ha hq) hz
    (le_trans (Nat.mul_le_mul_right _ (by omega)) hw)
  have hv : (c+(i-1))*w≤2*d := by
    have ht : (i-1)*w+w=i*w := by rw [←Nat.succ_mul,show (i-1).succ=i by omega]
    rw [Nat.add_mul]
    omega
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<d))
  rw [Nat.mul_assoc (a w^_),quot]
  exact le_trans (Nat.mul_le_mul_left _ (term_mono hc₁))
    (le_trans hh (Nat.mul_le_mul_left _ (term_mono hv)))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_local_band
