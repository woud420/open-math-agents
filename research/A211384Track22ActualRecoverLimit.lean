import A211384Track22ActualRecoverLeft

/-!
# Bounding a quotient increase by the available interior terms
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem rise_strict (hp : 1 < p) (hi : 3 ≤ i) (he : ¬ Earlier n)
    (hg : interiorGain p i < Q p (i-1)*fee n i + d*a i) :
    Q p i < Q p (i-1)+d+K p i := by
  by_contra! hs
  have hk := pitch_pos hp (by omega : 0 < i)
  have hd := Nat.dvd_sub (pitch_dvd hp hi) (dvd_refl (K p i))
  have ht := recover_gain hp hi (b:=Q p i-K p i) (by omega) hd (by omega)
  have hj := fee_bound he (i-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hj
  have hl := Nat.mul_le_mul_right (a (i-1))
    (by omega : d ≤ Q p i-K p i-Q p (i-1))
  have hx := Nat.mul_le_mul_right (a i-a (i-1))
    (by omega : Q p (i-1)+d ≤ Q p i-K p i)
  have hv := Nat.mul_le_mul_left (Q p (i-1)) (by omega : fee n i ≤ a i-a (i-1))
  rw [Nat.add_mul,Nat.mul_sub d] at hx
  have := Nat.mul_le_mul_left d (term_mono (Nat.sub_le i 1))
  omega

theorem rise_locked (hp : 1 < p) (hi : 3 ≤ i) (he : ¬ Earlier n)
    (hd : K p i ∣ Q p (i-1)) (hg : interiorGain p i < Q p (i-1)*fee n i) :
    Q p i ≤ Q p (i-1) := by
  by_contra! hh
  have h := recover_gain hp hi le_rfl hd hh
  have hj := fee_bound he (i-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hj
  have hv := Nat.mul_le_mul_left (Q p (i-1)) (by omega : fee n i ≤ a i-a (i-1))
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.rise_strict
#print axioms A211384Rounding.LastFall.rise_locked
