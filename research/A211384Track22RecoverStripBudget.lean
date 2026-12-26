import A211384Track22RecoverStripSupply

/-!
# The cost at the trial cap is smaller than the number of primes
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

variable {K L v X : ℕ}

theorem strip_total (hu : 16 ≤ u) (hk : K ≤ u) (hv : 0 < v) (hx : X ≤ v) :
    2*K*(3+(v+X)*((K+2)*(K+1)+1)) ≤ v*u^6 := by
  have hh := Nat.mul_le_mul (show K+2 ≤ 2*u by omega) (show K+1 ≤ 2*u by omega)
  have he : (K+2)*(K+1)+1 ≤ 5*u^2 := by nlinarith
  have ht := Nat.mul_le_mul (by omega : v+X ≤ 2*v) he
  have h₁ : 1 ≤ v*u^2 := Nat.mul_pos hv (Nat.pow_pos (by omega))
  have h₂ := Nat.mul_le_mul (by omega : 2*K ≤ 2*u)
    (by linarith only [h₁,ht] : 3+(v+X)*((K+2)*(K+1)+1) ≤ 13*v*u^2)
  have h₃ := Nat.mul_le_mul_left (v*u^3) (show 26 ≤ u^3 from
    (by decide : 26 ≤ 16^3).trans (Nat.pow_le_pow_left hu _))
  linarith only [h₂,h₃]

theorem strip_total_cost (hl : 12 ≤ L) (hh : 80001*L ≤ K) (hk : K ≤ 2^L) :
    2*K*(3+(2^(K-37006*L)+2^(2*L)*2^(8*L)*(5*2^(36000*L))*2^(K-80000*L))*
      ((K+2)*(K+1)+1)) ≤ 2^(K-37000*L) := by
  have hx : 2^(2*L)*2^(8*L)*(5*2^(36000*L))*2^(K-80000*L) ≤ 2^(K-37006*L) := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (by decide : 5 ≤ 2^3)))).trans ?_
    simp only [←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ht := strip_total (u:=2^L) (by omega) hk (Nat.two_pow_pos _) hx
  rw [←Nat.pow_mul,←Nat.pow_add 2 (K-37006*L) (L*6),show K-37006*L+L*6=K-37000*L by omega] at ht
  exact ht

theorem strip_power_dvd (hh : 80001*L ≤ K) :
    2^(36*L) ∣ 2*2^(K-37000*L) :=
  dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

theorem strip_width (hl : 12 ≤ L) (hh : 80001*L ≤ K) :
    100*(2*2^(K-37000*L)) ≤ 2^(8*L)*2^(K-37006*L) := by
  refine (Nat.mul_le_mul_right _ (by decide : 100 ≤ 2^7)).trans ?_
  rw [←Nat.pow_succ',←Nat.pow_add,←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem strip_length (hl : 12 ≤ L) :
    2^(8*L)*scaleLength (50*L) ≤ 2^(36000*L) := by
  unfold scaleLength
  rw [←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.strip_total
#print axioms A211384Rounding.LastFall.strip_total_cost
#print axioms A211384Rounding.LastFall.strip_power_dvd
#print axioms A211384Rounding.LastFall.strip_width
#print axioms A211384Rounding.LastFall.strip_length
