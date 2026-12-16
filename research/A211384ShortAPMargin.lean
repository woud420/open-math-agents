import A211384TenthSupply

/-!
# Prime supply in the tenth interval with room for one exceptional residue class
-/

noncomputable section
namespace A211384Short
open A211384Tenth
open Finset Real Chebyshev
open ArithmeticFunction hiding log
set_option maxHeartbeats 3000000

private theorem ap_cost {k m : ℕ} (hle : k ≤ m) :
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

private theorem ap_cheap_log {x : ℝ} (hx : 2^127 ≤ x) :
    log x ≤ 100*x/2^127 := by
  have h₀ : 0<x := by linarith
  have h₁ := log_le_sub_one_of_pos (show 0<x/2^127 by positivity)
  rw [log_div h₀.ne' (by positivity),log_pow] at h₁
  norm_num at h₁
  linarith [log_two_lt_d9]

theorem ap_margin {m : ℕ} (hm : 2^127 ≤ m) :
    θ (m:ℝ) + (m:ℝ)/6000 + 100001 * Real.log (10*m/9:ℕ) < θ (10*m/9:ℕ) := by
  let C := 427744158668401096385610626880000
  let z := C*(10*m/C)
  let n := 10*m/9
  have hz₀ : 9*m ≤ z := by unfold z C;norm_num at hm;omega
  have hz₁ : z ≤ 10*m := Nat.mul_div_le ..
  have hz₂ : m-z/10 ≤ C := by unfold z C;omega
  have hz₃ : 10^37 ≤ z := by norm_num at hm ⊢;omega
  have hz₄ := supply hz₃ (dvd_mul_right ..)
  have hn : 2^127 ≤ n := by unfold n;omega
  have h₀ : (2:ℝ)^127 ≤ ↑m := by exact_mod_cast hm
  have h₁ : (2:ℝ)^127 ≤ ↑n := by exact_mod_cast hn
  have h₂ : (9:ℝ)*m ≤ z := by exact_mod_cast hz₀
  have h₃ : (n:ℝ) ≤ 2*m := by exact_mod_cast (by unfold n;omega : n≤2*m)
  have h₄ := ap_cost (show z/10 ≤ m by omega)
  have h₅ := mul_le_mul (show ((m-z/10:ℕ):ℝ) ≤ C by exact_mod_cast hz₂)
    (ap_cheap_log h₀) (log_nonneg (by linarith)) (by positivity)
  have h₆ := psi_mono (show (↑(z/9:ℕ):ℝ) ≤ n by exact_mod_cast
    (show z/9≤n by unfold n;omega))
  have h₇ := psi_sub_theta_le (show (1:ℝ)≤n by linarith)
  have h₈ := (A211384SixthBand.light (x:=n) (y:=n) (by linarith) le_rfl).2
  have h₉ := ap_cheap_log h₁
  change θ (m:ℝ) + (m:ℝ)/6000 + 100001 * Real.log n < θ n
  unfold C at h₅
  norm_num at h₅
  linarith [theta_le_psi (↑m)]

end A211384Short
#print axioms A211384Short.ap_margin
