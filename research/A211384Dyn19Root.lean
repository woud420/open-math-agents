import A211384Dyn19Rebound

/-!
# A lower bound which grows with m
-/
noncomputable section
namespace A211384Six18
open Finset Real Chebyshev A211384Cheb A211384Short A211384AP
open ArithmeticFunction hiding log
open A211384Band18 hiding tailCost allows passes window bounds clean_data common data prize mass tail_upper ceiling
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

variable {z m : ℕ}


theorem slowlog (hz₀ : 2*10^39≤z) : log z ≤ Real.sqrt z/10^11 := by
  have h₀ : 2*(10:ℝ)^39≤z := by exact_mod_cast hz₀
  have h₁ : 0<(z:ℝ) := by linarith
  have h₂ : (10:ℝ)^19 ≤ √(z:ℝ) := by
    rw [Real.le_sqrt (by positivity) (by linarith)]
    linarith
  have h₃ := log_le_sub_one_of_pos (show 0<√(z:ℝ)/2^40 by positivity)
  rw [log_div (by positivity) (by positivity),log_sqrt h₁.le,log_pow] at h₃
  norm_num at h₃
  linarith [log_two_lt_d9]

theorem slowprice (hz₀ : 2*10^39≤z) (hz : m≤z) {q : ℕ} (hq : q ≤ 10000*m.sqrt) :
    q*log z ≤ (z:ℝ)/10^7 := by
  have h₀ : (m.sqrt:ℝ)≤√(z:ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    rw [sq]
    exact_mod_cast (Nat.sqrt_le m).trans hz
  calc
    _ ≤ (10000*√(z:ℝ))*(√(z:ℝ)/10^11) := by
      apply mul_le_mul _ (slowlog hz₀) (log_natCast_nonneg z) (by positivity)
      exact (by exact_mod_cast hq : (q:ℝ)≤10000*(m.sqrt:ℝ)).trans (by linarith)
    _ = _ := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) z)]

theorem many_sqrt (hw : 2000*(z:ℝ)≤prize z) (hz₀ : 2*10^39≤z) (hm : 2≤ m) (hz : m≤z)
    (hr : m-z/18 ≤ 10^29) : 10000*m.sqrt < (selected m z).card := by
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

  have h₆ := slowprice hz₀ hz hc
  linarith only [hw,h₀,hlog,h₃,h₄,h₅,h₆,price hm hz]
theorem supply_sqrt (h : window 0 15000) (hm : 2^127 ≤ m) {k : ℕ} (hk : k≤10000*m.sqrt) :
    ∃ f : Fin k ↪o ℕ, ∀ i, (f i).Prime ∧ m<f i ∧ 5*f i<6*m ∧ f i%16=11 := by
  let c := 30*common
  let z := c*(18*m/c)
  have hz₀ : 2*10^39 ≤ z ∧ m≤z ∧ m-z/18≤10^29 ∧ z≤18*m := by
    unfold z c common
    norm_num at hm ⊢
    omega
  let S := selected m z
  have h₀ : 10000*m.sqrt<S.card := many_sqrt (mass h rfl hz₀.1) hz₀.1 (by norm_num at hm;omega)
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
#print axioms A211384Six18.supply_sqrt

namespace A211384Dyn19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge18
set_option maxHeartbeats 3000000
variable {m z y : ℕ}

theorem rebound_sqrt (hm : 2^127≤ m) (hz : 18*m≤5*z)
    (hb : a (9*m/5)≤2*a m) : 5000*m.sqrt*a m<a z := by
  obtain ⟨f,hf⟩ := A211384Six18.supply_sqrt A211384Six18.scanned hm le_rfl
  have hm₀ : 2≤ m := (by decide : 2≤2^127).trans hm
  have h₀ (i : Fin (10000*m.sqrt)) :
      (f i).Prime ∧ m<f i ∧ 3*f i<z ∧
      2∣a ((3*f i-1)/2) ∧ 2∣a ((3*f i-1)/2-1) ∧ a ((3*f i-1)/2)≤2*a m := by
    obtain ⟨hp,hl,ht,hc⟩ := hf i
    exact ⟨hp,hl,by omega,(by decide +kernel : 2∣a 8).trans (term_dvd (by omega)),
      (by decide : 2∣a 3).trans (term_dvd (by omega)),
      (increasing.monotone (by omega)).trans hb⟩
  have hp : 0 < m.sqrt := Nat.sqrt_pos.mpr (by omega)
  have h₁ := jumps hm₀ (by decide) (by positivity) f h₀
  rw [mul_assoc] at h₁ ⊢
  omega

theorem group_sqrt (hm : 2^127≤ m) (hv : mult 2 m=2)
    (hl : 9*m≤5*y) (hu : y≤2*m) : 2500*m.sqrt< mult 2 y := by
  have hb : a (2*m)=2*a m := by rw [mult_eq,hv]
  have ht := rebound_sqrt (m:=m) (z:=2*y) hm (by omega)
    ((increasing.monotone (by omega)).trans_eq hb)
  have hs := Nat.mul_le_mul_left (2500*m.sqrt) ((increasing.monotone hu).trans_eq hb)
  apply Nat.lt_of_mul_lt_mul_right (a:=a y)
  rw [←mult_eq]
  apply lt_of_le_of_lt hs
  rw [show 2500*m.sqrt*(2*a m)=5000*m.sqrt*a m by ring]
  exact ht

end A211384Dyn19
#print axioms A211384Dyn19.rebound_sqrt
#print axioms A211384Dyn19.group_sqrt
