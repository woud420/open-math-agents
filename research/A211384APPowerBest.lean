import A211384ShortFreeTen
import A211384EdgeThreePrimes

/-!
# A uniform superquadratic estimate before the first exceptional term
-/
noncomputable section
namespace A211384AP
open Finset Real Chebyshev A211384Cheb A211384Short
open ArithmeticFunction hiding log
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
variable {m n k N : ℕ}

/-- The integer rounding in dividing an index by ten fits within the growth margin. -/
private theorem rounded_power (hk : 600≤k) (hn : n≤10*k+9) :
    n^11 ≤ 160^5 * k^11 := by
  have h : 200*n ≤ 2003*k := by omega
  have h₀ := Nat.pow_le_pow_left h 11
  rw [mul_pow,mul_pow] at h₀
  have h₁ := Nat.mul_le_mul_right (k^11) (by decide : 2003^11 ≤ 200^11*160^5)
  rw [mul_assoc] at h₁
  exact Nat.le_of_mul_le_mul_left (h₀.trans h₁) (by positivity)

private theorem power_step {A B x y : ℕ}
    (hk : 600≤k) (hn : n≤10*k+9)
    (ha : 160*A≤B) (hh : k^11 * x ≤ y*A^5) :
    n^11 * x ≤ y*B^5 := by
  calc
    n^11 * x ≤ (160^5 * k^11)*x := Nat.mul_le_mul_right x (rounded_power hk hn)
    _ = 160^5 * (k^11 * x) := by rw [mul_assoc]
    _ ≤ 160^5 * (y*A^5) := Nat.mul_le_mul_left _ hh
    _ = y*(160*A)^5 := by rw [mul_pow,mul_left_comm]
    _ ≤ y*B^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)

private theorem base_power {u v : ℕ} (h : 10*n ≤ u*m) (hl : v*a m ≤ a n)
    (hp : u^11 ≤ 20^11*v^5) :
    (10*n)^11 * (a m)^5 ≤ (20*m)^11 * (a n)^5 := by
  calc
    (10*n)^11 * (a m)^5 ≤ (u*m)^11 * (a m)^5 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 11)
    _ = (m^11 * u^11) * (a m)^5 := by rw [mul_comm u,mul_pow]
    _ ≤ (m^11*(20^11*v^5)) * (a m)^5 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)
    _ = (20*m)^11 * (v*a m)^5 := by ring
    _ ≤ (20*m)^11 * (a n)^5 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)

theorem superquadratic (hm : 600≤ m) (hl : m≤n) (hu : n≤N) (he : ¬Earlier N) :
    (10*n)^11 * (a m)^5 ≤ (20*m)^11 * (a n)^5 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h₀ : 10*m≤n
    · let k := n/10
      have hk : m≤k := by unfold k;omega
      have h₁ : 10*k≤n := by unfold k;omega
      have h₂ := ten_free (hm.trans hk) (h₁.trans hu) he
      have h₃ := ih k (by omega) hk (by omega)
      rw [mul_pow 10 k,mul_comm (10^11),mul_assoc] at h₃
      rw [mul_pow 10 n,mul_comm (10^11),mul_assoc]
      exact power_step (hm.trans hk) (by unfold k;omega)
        (h₂.le.trans (increasing.monotone h₁)) h₃
    by_cases hh : 20*m<10*n
    · have hg : 2*a m ≤ a n := (double_le (by omega : 0 < m)).trans
        (increasing.monotone (by omega))
      by_cases h : 2^127 ≤ m
      · by_cases hh' : 9*m ≤ 4*n
        · have hl' := two_ninth h hh' hu he
          by_cases hb : 51*m ≤ 10*n
          · let r := 9*m/4 + 1
            have h₁ : 9*m ≤ 4*r := by unfold r;omega
            have h₂ : 9*r ≤ 4*n := by unfold r;omega
            have hh₁ := two_ninth h h₁ (by omega) he
            have hh₂ := two_ninth (h.trans (by omega : m ≤ r)) h₂ hu he
            have h₃ : 36*a m ≤ a n := by omega
            by_cases h₄ : 89*m ≤ 10*n
            · let s := 63*m/16+1
              have h₅ : 63*m ≤ 16*s := by unfold s;omega
              have h₆ : 9*s ≤ 4*n := by unfold s;omega
              have h₇ := sixteen_big h h₅ (by omega) he
              have h₈ := two_ninth (h.trans (by omega : m ≤ s)) h₆ hu he
              exact base_power (by omega : 10*n ≤ 100*m)
                (by omega : 96*a m ≤ a n) (by decide)
            exact base_power (by omega : 10*n ≤ 89*m) h₃ (by decide)
          by_cases hc : 4*m ≤ n
          · have h₁ := four_eighteen (by omega : 200 ≤ m) (hc.trans hu) he
            have h₂ := Nat.mul_le_mul_right (a m) h₁
            rw [←mult_eq] at h₂
            exact base_power (by omega : 10*n ≤ 51*m)
              (h₂.trans (increasing.monotone hc)) (by decide)
          exact base_power (by omega : 10*n ≤ 40*m) hl'.le (by decide)
        exact base_power (by omega : 10*n ≤ 23*m) hg (by decide)
      by_cases hx : 10*m ≤ 3*n+6
      · have := A211384Universal.Budget.effective hm (by norm_num at h ⊢;omega) hx
        exact base_power (by omega : 10*n ≤ 100*m)
          (by omega : 292*a m ≤ a n) (by decide)
      by_cases hb : 3*m ≤ n
      · have h₀ := A211384Global.triple (by omega : 0 < m)
        exact base_power (by omega : 10*n ≤ 34*m)
          (h₀.trans (increasing.monotone hb)) (by decide)
      by_cases hc : 27*m ≤ 10*n
      · have h₀ : 3*a m ≤ a n := by
          by_cases h₁ : 2250000 ≤ m
          · obtain ⟨s,t,u,hp,_,_,hs,ht,hu,ht'⟩ := A211384EdgeBertrand.three h₁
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
        exact base_power (by omega : 10*n ≤ 30*m) h₀ (by decide)
      exact base_power (by omega : 10*n ≤ 27*m) hg (by decide)
    exact base_power (by omega : 10*n ≤ 20*m)
      (by simpa using increasing.monotone hl : 1*a m ≤ a n) (by decide)

/-- In particular any multiple by a factor of at least 2049 grows faster than
the square of that factor. -/
theorem square_growth {h : ℕ} (hm : 600≤ m) (hh : 2049≤h)
    (hu : h*m≤N) (he : ¬Earlier N) : h^2 < mult h m := by
  have hl : m ≤ h*m := Nat.le_mul_of_pos_left _ (by omega)
  have hs := superquadratic hm hl hu he
  rw [mult_eq h m] at hs
  have hm' := pos m (by omega)
  have h₀ : 20^11 < 10^11*h := by omega
  have hm₀ : 0 < m := by omega
  have hh₀ : 0 < h := by omega
  have hg := Nat.mul_lt_mul_of_pos_right h₀
    (show 0 < m^11*h^10*(a m)^5 by positivity)
  by_contra! h'
  have h₁ := Nat.mul_le_mul_left ((20*m)^11)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right (a m) h') 5)
  have h₂ : (20*m)^11 * (h^2*a m)^5 < (10*(h*m))^11 * (a m)^5 := by
    convert hg using 1 <;> ring
  exact (hs.trans h₁).not_gt h₂

theorem drop_quadratic {h : ℕ} (hm : 600 ≤ m) (hh : 1025 ≤ h)
    (hv : mult 2 (h*m)=2) (he : ¬Earlier (2*(h*m))) :
    2*h^2 < mult h m := by
  have hx := square_growth hm (by omega : 2049 ≤ 2*h) (by rw [mul_assoc]) he
  have h₀ : mult (2*h) m = 2*mult h m := by
    apply Nat.eq_of_mul_eq_mul_right (pos m (by omega))
    rw [←mult_eq,mul_assoc,mul_assoc,←mult_eq,mult_eq 2 (h*m),hv]
  rw [h₀,mul_pow] at hx
  omega

end A211384AP
#print axioms A211384AP.superquadratic
#print axioms A211384AP.square_growth
#print axioms A211384AP.drop_quadratic
