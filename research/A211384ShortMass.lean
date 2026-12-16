import A211384ShortSupply

/-!
# From a bound on prime powers to a short interval of primes
-/

noncomputable section
namespace A211384Short
open Finset Real Chebyshev
open ArithmeticFunction hiding log
set_option maxHeartbeats 3000000

private theorem cost {k m : ℕ} (hle : k ≤ m) :
    ψ (m:ℝ) ≤ ψ (k:ℝ)+(m-k:ℕ)*log m := by
  unfold psi
  rw [Nat.floor_natCast,Nat.floor_natCast,←sum_Ioc_consecutive _ (Nat.zero_le k) hle]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _j ∈ Ioc k m, log m := sum_le_sum (fun j hj => by
      obtain ⟨hj,hj'⟩ := mem_Ioc.mp hj
      apply vonMangoldt_le_log.trans
      exact log_le_log (by exact_mod_cast (show 0<j by omega)) (by exact_mod_cast hj'))
    _ = _ := by rw [sum_const,Nat.card_Ioc,nsmul_eq_mul]

private theorem cheap_log {x : ℝ} (hx : 2^127 ≤ x) :
    log x ≤ 100*x/2^127 := by
  have h₀ : 0<x := by linarith
  have h₁ := log_le_sub_one_of_pos (show 0<x/2^127 by positivity)
  rw [log_div h₀.ne' (by positivity),log_pow] at h₁
  norm_num at h₁
  linarith [log_two_lt_d9]

theorem mass {m : ℕ} (hm : 2^127 ≤ m) :
    θ (m:ℝ) + 100001 * Real.log (19*m/17:ℕ) < θ (19*m/17:ℕ) := by
  let C := 68736996641738086633110563424000
  let z := C*(19*m/C)
  let n := 19*m/17
  have hz₀ : 18*m ≤ z := by unfold z C;norm_num at hm;omega
  have hz₁ : z ≤ 19*m := Nat.mul_div_le ..
  have hz₂ : m-z/19 ≤ C := by unfold z C;omega
  have hz₃ : 10^37 ≤ z := by norm_num at hm ⊢;omega
  have hz₄ := supply hz₃ (dvd_mul_right ..)
  have hn : 2^127 ≤ n := by unfold n;omega
  have h₀ : (2:ℝ)^127 ≤ ↑m := by exact_mod_cast hm
  have h₁ : (2:ℝ)^127 ≤ ↑n := by exact_mod_cast hn
  have h₂ : (18:ℝ)*m ≤ z := by exact_mod_cast hz₀
  have h₃ : (n:ℝ) ≤ 2*m := by exact_mod_cast (by unfold n;omega : n≤2*m)
  have h₄ := cost (show z/19 ≤ m by omega)
  have h₅ := mul_le_mul (show ((m-z/19:ℕ):ℝ) ≤ C by exact_mod_cast hz₂)
    (cheap_log h₀) (log_nonneg (by linarith)) (by positivity)
  have h₆ := psi_mono (show (↑(z/17:ℕ):ℝ) ≤ n by exact_mod_cast
    (show z/17≤n by unfold n;omega))
  have h₇ := psi_sub_theta_le (show (1:ℝ)≤n by linarith)
  have h₈ := (A211384SixthBand.light (x:=n) (y:=n) (by linarith) le_rfl).2
  have h₉ := cheap_log h₁
  change θ (m:ℝ) + 100001 * Real.log n < θ n
  unfold C at h₅
  norm_num at h₅
  linarith [theta_le_psi (↑m)]

end A211384Short
#print axioms A211384Short.mass
