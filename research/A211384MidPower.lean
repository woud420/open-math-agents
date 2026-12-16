import A211384MidRatio

/-!
# A uniform exponent of 83/37 before the first exceptional term
-/
namespace A211384Short.Mid
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {m n N : ℕ}

private theorem power_step {k A B : ℕ}
    (hr : 10000*n ≤ 22225*k) (hg : 6*a k≤a n)
    (hh : k^83 * A ≤ B*(a k)^37) :
    n^83 * A ≤ B*(a n)^37 := by
  have h₀ := Nat.pow_le_pow_left hr 83
  rw [mul_pow,mul_pow] at h₀
  have h₁ := Nat.mul_le_mul_right (k^83) (by decide : 22225^83 ≤ 10000^83*6^37)
  rw [mul_assoc] at h₁
  have h₂ : n^83 ≤ 6^37*k^83 := Nat.le_of_mul_le_mul_left (h₀.trans h₁) (by positivity)
  calc
    n^83 * A ≤ (6^37 * k^83)*A := Nat.mul_le_mul_right _ h₂
    _ = 6^37 * (k^83 * A) := by rw [mul_assoc]
    _ ≤ 6^37 * (B*(a k)^37) := Nat.mul_le_mul_left _ hh
    _ = B*(6*a k)^37 := by rw [mul_pow,mul_left_comm]
    _ ≤ B*(a n)^37 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg _)

private theorem base_power {u v : ℕ} (h : 10*n ≤ u*m) (hl : v*a m ≤ a n)
    (hp : u^83 ≤ 20^83*v^37) :
    n^83 * (a m)^37 ≤ (2*m)^83 * (a n)^37 := by
  refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0<10^83)
  rw [←mul_assoc,←mul_pow,←mul_assoc (10^83),←mul_pow,←mul_assoc 10 2]
  calc
    (10*n)^83 * (a m)^37 ≤ (u*m)^83 * (a m)^37 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
    _ = (m^83 * u^83) * (a m)^37 := by rw [mul_comm u,mul_pow]
    _ ≤ (m^83*(20^83*v^37)) * (a m)^37 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)
    _ = (20*m)^83 * (v*a m)^37 := by rw [mul_pow 20,mul_pow v];ac_rfl
    _ ≤ (20*m)^83 * (a n)^37 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)

/-- Iterate the 20/9 estimate where the prime sample applies. Below that threshold,
use the finite tenfold estimate, whose margin covers rounding. -/
theorem superquadratic (hm : 600≤ m) (hl : m≤n) (hu : n≤N) (he : ¬Earlier N) :
    n^83 * (a m)^37 ≤ (2*m)^83 * (a n)^37 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hr : 20*m≤9*n ∧ 20*2^127≤9*n
    · let k := 9*n/20
      have hk : m≤k := by unfold k;omega
      have hk' : 2^127≤k := by unfold k;omega
      have hs : 20*k≤9*n := by unfold k;omega
      have hb : 10000*n ≤ 22225*k := by unfold k;norm_num at hr;omega
      exact power_step hb (double_tenth hk' hs hu he).le (ih k (by omega) hk (by omega))
    by_cases hx : 10*m≤n
    · let k := n/10
      have hk : m≤k := by unfold k;omega
      have hk' : k≤2^128 := by unfold k;norm_num at hr ⊢;omega
      have hg := A211384Universal.Budget.effective (m:=k) (z:=n) (hm.trans hk) hk'
        (by unfold k;omega)
      have hh := ih k (by unfold k;omega) hk (by unfold k;omega)
      have h₀ := Nat.pow_le_pow_left (by unfold k;omega : 200*n ≤ 2003*k) 83
      rw [mul_pow,mul_pow] at h₀
      have h₁ := Nat.mul_le_mul_right (k^83) (by decide : 2003^83 ≤ 200^83*292^37)
      rw [mul_assoc] at h₁
      have h₂ : n^83 ≤ 292^37*k^83 := Nat.le_of_mul_le_mul_left (h₀.trans h₁) (by positivity)
      calc
        _ ≤ (292^37 * k^83)*(a m)^37 := Nat.mul_le_mul_right _ h₂
        _ = 292^37 * (k^83 * (a m)^37) := by rw [mul_assoc]
        _ ≤ 292^37 * ((2*m)^83*(a k)^37) := Nat.mul_le_mul_left _ hh
        _ = (2*m)^83*(292*a k)^37 := by rw [mul_pow 292,mul_left_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    by_cases h₂ : 2*m≤n
    · have hg := (double_le (by omega : 0 < m)).trans (increasing.monotone h₂)
      by_cases h₀ : 27*m ≤ 10*n
      · have h : m ≤ 2^128 := by norm_num at hr ⊢;omega
        by_cases hy : 10*m ≤ 3*n+6
        · have := A211384Universal.Budget.effective hm h hy
          exact base_power (by omega : 10*n ≤ 100*m) (by omega : 292*a m ≤ a n) (by decide)
        by_cases hb : 3*m ≤ n
        · exact base_power (by omega : 10*n ≤ 34*m)
            ((A211384Global.triple (by omega : 0 < m)).trans (increasing.monotone hb)) (by decide)
        have h₁ : 3*a m ≤ a n := by
          by_cases hs : 2250000 ≤ m
          · obtain ⟨s,t,u,hp,_,_,hs,ht,hu,ht'⟩ := A211384EdgeBertrand.three hs
            have := prime_multiple hp (by omega)
            have := mult_lower hp.pos 2
            have h₂ := Nat.mul_le_mul_right (a s) (by omega : 3 ≤ mult 2 s)
            rw [←mult_eq] at h₂
            have := increasing hs
            have := increasing (show 2*s<n by omega)
            omega
          have := initial_forty (by omega : 155≤ m) (by omega)
          have := increasing (show 2*m<n by omega)
          omega
        exact base_power (by omega : 10*n ≤ 30*m) h₁ (by decide)
      exact base_power (by omega : 10*n ≤ 27*m) hg (by decide)
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (le_of_not_ge h₂) _)
      (Nat.pow_le_pow_left (increasing.monotone hl) _)

end A211384Short.Mid
#print axioms A211384Short.Mid.superquadratic
