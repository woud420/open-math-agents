import A211384WideTilt

/-!
# A gap at every divisor of the lower interval

Use the scaled tangent with c=2. Both deficits are even, hence
for odd X the exact obstruction would make the second deficit a
multiple of 2X. Only the large-error and constant cases remain.
-/

namespace A211384Wide
open A211384ABC OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Filter
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 14000

private theorem growth {e X : ℕ} (he : 11≤e) (hx : 2^20≤X) :
    (radical (2*X^e))^1000 * (2*X)^4100 ≤ (2*X^e)^499 := by
  have hx₀ : 0<X := by omega
  have h₀ : radical (2*X^e) ≤ 2*X := by
    have h : radical ((2:ℕ).gcd (X^e)) * radical (2*X^e) = radical 2 * radical (X^e) :=
      Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul 2 (X^e) id
    rw [rad_pow X (by omega)] at h
    exact (Nat.le_mul_of_pos_left _ (rad_pos (Nat.gcd_pos_of_pos_left _ (by decide)))).trans
      (h.le.trans (Nat.mul_le_mul (Nat.le_of_dvd (by decide) (rad_dvd _))
        (Nat.le_of_dvd hx₀ (rad_dvd _))))
  apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₀ 1000))
  rw [←pow_add,mul_pow,mul_pow,←pow_mul]
  have h₁ : (2:ℕ)^5100≤X^255 := by
    apply le_trans _ (Nat.pow_le_pow_left hx 255)
    rw [←pow_mul]
  exact (Nat.mul_le_mul_right _ h₁).trans ((le_of_eq (pow_add _ _ _).symm).trans
    ((Nat.pow_le_pow_right hx₀ (by omega : 255+(1000+4100)≤e*499)).trans
    (Nat.le_mul_of_pos_left _ (by positivity))))

theorem scaled_gap {e X E x y u v : ℕ}
    (he : 11≤e) (hx : 2^20≤X) (ho : Odd X) (hx' : 2*X≤x)
    (hd : X∣x) (hxy : x<y) (hE : 0<E) (hE' : E<X)
    (h₀ : x*u+2*X=2*X^e) (h₁ : y*v+2*E=2*X^e)
    (ht : (heightThreshold (1/1000):ℝ)≤L (2*X^e)/2) :
    Flat (2*X^e) (2*X) x y ∨ Forced (2*X^e) (2*X) x y := by
  have hr := growth he hx
  have hp : 0<X := by omega
  have ha : X^2∣2*X^e := dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  have h₂ : v≤u := by
    by_contra! h
    have h₃ := Nat.mul_le_mul_left x (show u+1≤v by omega)
    rw [mul_add,mul_one] at h₃
    have := Nat.mul_le_mul_right v hxy.le
    omega
  rcases h₂.eq_or_lt with rfl|h
  · have hv : 0<v := Nat.pos_of_mul_pos_left (show 0<y*v by omega)
    exact .inl ⟨v,hv,h₀,by omega,by rw [Nat.sub_mul];omega⟩
  have h₃ : ¬X∣2*(2*E) := by
    have h₄ := Nat.coprime_two_right.mpr ho
    intro hn
    exact hE'.not_ge (Nat.le_of_dvd hE (h₄.dvd_of_dvd_mul_left
      (h₄.dvd_of_dvd_mul_left hn)))
  have h₅ := scaled_twist hp ha rfl hd hxy h h₀ h₁ (by omega) h₃
  have h₆ := radical_near (by positivity) ((show 4≤2*X by omega).trans (le_max_left ..)) ht h₅
  have h₇ : 2*X<(y-x)*(u-v) := by
    by_contra! h'
    rw [max_eq_left h'] at h₆
    exact h₆.not_ge hr
  rw [max_eq_right h₇.le] at h₆
  exact .inr ⟨_,h₇,drop_bound (by omega) hx' h₀ hxy (by omega) h,h₆⟩

#print axioms scaled_gap
end A211384Wide
