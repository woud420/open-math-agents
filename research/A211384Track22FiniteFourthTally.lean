import A211384Track22FiniteFourthRepeat

/-!
# Bootstrapping the number of prime divisors with the saved factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem root_tally {Y R D X T : Nat} (hy : 1<Y) (_hr : 0<R)
    (hc : D^k*X*R^(d-2)≤Y^d) (ht : Y^t<T*(D^k*X)) (hs : T≤R^(d-2)) : t<d := by
  apply (Nat.pow_lt_pow_iff_right hy).mp
  apply lt_of_lt_of_le ht
  rw [Nat.mul_comm]
  exact le_trans (Nat.mul_le_mul_left _ hs) hc

theorem root_boost {Y R D X T : Nat} (hy : 1<Y) (hr : 0<R)
    (hc : D^k*X*R^(d-2)≤Y^d)
    (hd : Y^u≤T^b*D) (hx : Y^v<T^c*X)
    (hs : T≤R) (he : b*k+c≤d-2) : u*k+v<d := by
  apply root_tally hy hr hc (T:=T^(b*k+c))
  · rw [Nat.pow_add,Nat.pow_mul,Nat.pow_add,Nat.pow_mul,Nat.mul_mul_mul_comm,←Nat.mul_pow]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hx (Nat.pow_pos (Nat.pow_pos (by omega))))
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd _))
  exact le_trans (Nat.pow_le_pow_left hs _) (Nat.pow_le_pow_right hr he)

theorem Peak.root_two (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (ht : ∀ r∈z.primeFactors,p^k<r) (hp : 3≤p)
    (h₁ : a (z-1)^3<c*a z) (h₂ : c≤a (Nat.sqrt z)) :
    2*k+3<z.primeFactors.card := by
  have hy := step_base_size (by omega : 26≤z)
  have hw := Nat.lt_of_lt_of_le h₁ (Nat.mul_le_mul_left _
    (Nat.le_trans (h.interp_half (by omega) hp)
      (Nat.mul_le_mul h.loss.le (term_mono (show (z+1)/2≤z-1 by omega)))))
  rw [Nat.pow_succ,←Nat.mul_assoc] at hw
  have hd := Nat.lt_of_mul_lt_mul_right hw
  have hx := h.rung_scale_many hz hs hf hh hp ht
  have hb : c^1=c := Nat.pow_one c
  exact root_boost (by omega : 1<a (z-1)) (positive (Nat.sqrt_pos.mpr (by omega)))
    (h.root_side hz hs hf hh ht hp) (b:=1) (c:=1) (u:=2) (v:=3) (T:=c) (by rw [hb];exact hd.le)
    (by rwa [hb]) h₂ (by omega)

end A211384Rounding
#print axioms A211384Rounding.root_tally
#print axioms A211384Rounding.root_boost
#print axioms A211384Rounding.Peak.root_two
