import A211384Bit19Log

/-!
# Prime counts with an explicit logarithmic denominator
-/
noncomputable section
namespace A211384Bit19
open Finset Real Chebyshev A211384Cheb A211384Short A211384AP
open ArithmeticFunction hiding log

set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

variable {z m k : ℕ}

theorem many_log (hk : 1000000*k*costLog m≤3*m) (hl : 3*m≤z) (hu : z≤18*m)
    (hw : 1500*(z:ℝ)≤prize z) (hz₀ : 10^39≤z) (hm : 4≤ m) (hz : m≤z)
    (hr : m-z/4 ≤ 10^29) : k < (selected m z).card := by
  by_contra! hc
  have h₀ : (10:ℝ)^39≤z := by exact_mod_cast hz₀
  have h₁ : 0<(z:ℝ) := by linarith
  have h₂ := log_le_sub_one_of_pos (show 0<(z:ℝ)/2^126 by positivity)
  rw [log_div h₁.ne' (by positivity),log_pow] at h₂
  norm_num at h₂
  have hlog : log z ≤ (z:ℝ)/10^35 := by linarith [log_two_lt_d9]
  have h₃ := psi_sub_theta_le (show 1 ≤ (z:ℝ) by linarith)
  have h₄ := (A211384SixthBand.light (x:=z) (y:=z) (by linarith) le_rfl).2
  have h₅ := mul_le_mul_of_nonneg_right
    (by exact_mod_cast hr : ((m-z/4:ℕ):ℝ)≤10^29) (log_natCast_nonneg z)
  have h₆ := log_budget (by omega : 0< m) hz hu
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)).trans hk) hl
  linarith only [hw,h₀,hlog,h₃,h₄,h₅,h₆,price hm hz]

theorem supply_log (hm : 2^128 ≤ m) (hk : 1000000*k*costLog m≤3*m) :
    ∃ f : Fin k ↪o ℕ, ∀ i, (f i).Prime ∧ m<f i ∧ 3*f i<4*m ∧ f i%32=11 := by
  let c := 30*common
  let z := c*(4*m/c)
  have hz₀ : 10^39 ≤ z ∧ m≤z ∧ m-z/4≤10^29 ∧ z≤4*m := by
    unfold z c common
    norm_num at hm ⊢
    omega
  let S := selected m z
  have h₀ : k<S.card := many_log hk (by have := hz₀.2.2.1;norm_num at hm;omega)
    (by have := hz₀.2.2.2;omega) (mass verified_sweep rfl hz₀.1) hz₀.1 (by norm_num at hm;omega)
    hz₀.2.1 hz₀.2.2.1
  have h₁ : k≤(S.erase (z/3)).card := by rw [card_erase_eq_ite];split <;> omega
  refine ⟨(S.erase (z/3)).orderEmbOfCardLe h₁,fun i => ?_⟩
  let y := (S.erase (z/3)).orderEmbOfCardLe h₁ i
  change y.Prime ∧ m<y ∧ 3*y<4*m ∧ y%32=11
  obtain ⟨he,hy⟩ := mem_erase.mp ((S.erase (z/3)).orderEmbOfCardLe_mem h₁ i)
  obtain ⟨⟨hl,hu⟩,hp,hr⟩ := (mem_filter.mp hy).imp_left mem_Ioc.mp
  change y≠z/3 at he
  change y≤z/3 at hu
  exact ⟨hp,hl,by omega,hr⟩

end A211384Bit19
#print axioms A211384Bit19.supply_log

namespace A211384Six18
open Finset Real Chebyshev A211384Cheb A211384Short A211384AP
open ArithmeticFunction hiding log
open A211384Band18 hiding tailCost allows passes window bounds clean_data common data prize mass tail_upper ceiling
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

open A211384Bit19 (costLog log_budget)
variable {z m k : ℕ}

theorem many_log (hk : 1000000*k*costLog m≤3*m) (hl : 3*m≤z) (hu : z≤18*m)
    (hw : 2000*(z:ℝ)≤prize z) (hz₀ : 2*10^39≤z) (hm : 2≤ m) (hz : m≤z)
    (hr : m-z/18 ≤ 10^29) : k < (selected m z).card := by
  by_contra! hc
  have h₀ : 2*(10:ℝ)^39≤z := by exact_mod_cast hz₀
  have h₁ : 0<(z:ℝ) := by linarith
  have h₂ := log_le_sub_one_of_pos (show 0<(z:ℝ)/2^126 by positivity)
  rw [log_div h₁.ne' (by positivity),log_pow] at h₂
  norm_num at h₂
  have hlog : log z ≤ (z:ℝ)/10^35 := by linarith [log_two_lt_d9]
  have h₃ := psi_sub_theta_le (show 1 ≤ (z:ℝ) by linarith)
  have h₄ := (A211384SixthBand.light (x:=z) (y:=z) (by linarith) le_rfl).2
  have h₅ := mul_le_mul_of_nonneg_right
    (by exact_mod_cast hr : ((m-z/18:ℕ):ℝ)≤10^29) (log_natCast_nonneg z)
  have h₆ := log_budget (by omega : 0< m) hz hu
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)).trans hk) hl
  linarith only [hw,h₀,hlog,h₃,h₄,h₅,h₆,price hm hz]

theorem supply_log (hm : 2^127 ≤ m) (hk : 1000000*k*costLog m≤3*m) :
    ∃ f : Fin k ↪o ℕ, ∀ i, (f i).Prime ∧ m<f i ∧ 5*f i<6*m ∧ f i%16=11 := by
  let c := 30*common
  let z := c*(18*m/c)
  have hz₀ : 2*10^39 ≤ z ∧ m≤z ∧ m-z/18≤10^29 ∧ z≤18*m := by
    unfold z c common
    norm_num at hm ⊢
    omega
  let S := selected m z
  have h₀ : k<S.card := many_log hk (by have := hz₀.2.2.1;norm_num at hm;omega)
    (by have := hz₀.2.2.2;omega) (mass scanned rfl hz₀.1) hz₀.1 (by norm_num at hm;omega)
    hz₀.2.1 hz₀.2.2.1
  have h₁ : k≤(S.erase (z/15)).card := by rw [card_erase_eq_ite];split <;> omega
  refine ⟨(S.erase (z/15)).orderEmbOfCardLe h₁,fun i => ?_⟩
  let y := (S.erase (z/15)).orderEmbOfCardLe h₁ i
  change y.Prime ∧ m<y ∧ 5*y<6*m ∧ y%16=11
  obtain ⟨he,hy⟩ := mem_erase.mp ((S.erase (z/15)).orderEmbOfCardLe_mem h₁ i)
  obtain ⟨⟨hl,hu⟩,hp,hr⟩ := (mem_filter.mp hy).imp_left mem_Ioc.mp
  change y≠z/15 at he
  change y≤z/15 at hu
  exact ⟨hp,hl,by omega,hr⟩

end A211384Six18
#print axioms A211384Six18.supply_log
