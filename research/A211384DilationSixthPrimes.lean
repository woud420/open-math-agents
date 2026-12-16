import A211384DilationSixthUpper

/-!
# Many simultaneous samples on the first five dilations
-/
noncomputable section
namespace A211384SixthBand
open Finset Real Chebyshev A211384Cheb
open ArithmeticFunction hiding log
set_option maxHeartbeats 3500000

theorem mass {k : ℕ} (hk : 10^33≤k) :
    θ (150*(k+1):ℕ) + 201*log (180*k:ℕ) < θ (180*k:ℕ) := by
  have hk' : (10:ℝ)^33 ≤ ↑k := by exact_mod_cast hk
  have h₁ := (weight_error (show 0 < 6*k by omega)).1.trans (cheb (6*k)).1
  have h₂ := (theta_le_psi (↑(150*(k+1):ℕ))).trans
    (upper (by push_cast;linarith))
  have h₃ := psi_sub_theta_le (show (1:ℝ) ≤ ↑(30*(6*k)) by
    exact_mod_cast (by omega : 1 ≤ 30*(6*k)))
  have h₄ := light (x:=180*k) (y:=180*k) (by linarith) le_rfl
  norm_num [← mul_assoc] at h₁ h₂ h₃ h₄ ⊢
  linarith [mul_le_mul_of_nonneg_right rates.1 (Nat.cast_nonneg (α:=ℝ) k)]

theorem many {m : ℕ} (hm : 2^128 ≤ m) :
    ∃ f : Fin 201 ↪o ℕ, ∀ i, (f i).Prime ∧ m<f i ∧ 5*f i<6*m := by
  let r := m/150
  let P := (Ioc (150*(r+1)) (180*r)).filter Nat.Prime
  have h : 201≤P.card := le_trans (by decide : 201≤202)
    (A211384EdgeBertrand.card_between (k:=201) (by
      simpa only [Nat.cast_ofNat] using mass (show 10^33≤r by unfold r;norm_num at hm ⊢;omega)))
  refine ⟨P.orderEmbOfCardLe h,?_⟩
  intro i
  let y := P.orderEmbOfCardLe h i
  change y.Prime ∧ m<y ∧ 5*y<6*m
  obtain ⟨⟨hl,hu⟩,hp⟩ := mem_filter.mp (P.orderEmbOfCardLe_mem h i) |>.imp_left mem_Ioc.mp
  change 150*(r+1)<y at hl
  change y≤180*r at hu
  change y.Prime at hp
  have he : y≠180*r := by
    intro he
    rcases (Nat.dvd_prime hp).mp (show 2∣y by omega) with h|h <;> omega
  unfold r at hl hu he
  exact ⟨hp,by omega,by omega⟩

end A211384SixthBand
#print axioms A211384SixthBand.many
