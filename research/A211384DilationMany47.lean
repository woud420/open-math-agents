import A211384DilationSixthPrimes

/-!
# Large sets of samples in intervals of aspect 47/40
-/
noncomputable section
namespace A211384SixthBand
open Finset Real Chebyshev A211384Cheb
open ArithmeticFunction hiding log
set_option maxHeartbeats 3500000

theorem cheaplog {x:ℝ} (hx : 10^28≤x) :
    log x ≤ x/10^9 := by
  have h₀ := Real.log_le_rpow_div (show 0≤x by linarith) (by norm_num : 0<(2:ℝ)⁻¹)
  rw [div_inv_eq_mul,←one_div,←Real.sqrt_eq_rpow] at h₀
  have h₁ : 2*(10:ℝ)^9 ≤ √x := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  nlinarith [Real.sq_sqrt (show 0≤x by linarith)]

theorem mass47 {k : ℕ} (hk : 10^33≤k) :
    θ (1200*(k+1):ℕ) + 100001*log (1410*k:ℕ) < θ (1410*k:ℕ) := by
  have hk' : (10:ℝ)^33 ≤ ↑k := by exact_mod_cast hk
  have h₁ := (weight_error (show 0 < 47*k by omega)).1.trans (cheb (47*k)).1
  have h₂ := (theta_le_psi (↑(1200*(k+1):ℕ))).trans
    (upper (by push_cast;linarith))
  have h₃ := psi_sub_theta_le (show (1:ℝ) ≤ ↑(30*(47*k)) by
    exact_mod_cast (by omega : 1 ≤ 30*(47*k)))
  have h₄ := light (x:=1410*k) (y:=1410*k) (by linarith) le_rfl
  have h₅ := cheaplog (x:=1410*k) (by linarith)
  norm_num [← mul_assoc] at h₁ h₂ h₃ h₄ ⊢
  linarith [mul_le_mul_of_nonneg_right rates.1 (Nat.cast_nonneg (α:=ℝ) k)]

theorem many47 {m : ℕ} (hm : 2^128 ≤ m) :
    ∃ f : Fin 100001 ↪o ℕ, ∀ i, (f i).Prime ∧ m<f i ∧ 40*f i<47*m := by
  let r := m/1200
  let P := (Ioc (1200*(r+1)) (1410*r)).filter Nat.Prime
  have h : 100001≤P.card := le_trans (by decide : 100001≤100002)
    (A211384EdgeBertrand.card_between (k:=100001) (by
      simpa only [Nat.cast_ofNat] using mass47 (show 10^33≤r by unfold r;norm_num at hm ⊢;omega)))
  refine ⟨P.orderEmbOfCardLe h,?_⟩
  intro i
  let y := P.orderEmbOfCardLe h i
  change y.Prime ∧ m<y ∧ 40*y<47*m
  obtain ⟨⟨hl,hu⟩,hp⟩ := mem_filter.mp (P.orderEmbOfCardLe_mem h i) |>.imp_left mem_Ioc.mp
  change 1200*(r+1)<y at hl
  change y≤1410*r at hu
  change y.Prime at hp
  have he : y≠1410*r := by
    intro he
    rcases (Nat.dvd_prime hp).mp (show 2∣y by omega) with h|h <;> omega
  unfold r at hl hu he
  exact ⟨hp,by omega,by omega⟩

end A211384SixthBand
#print axioms A211384SixthBand.many47
