import A211384WideJointRad

/-!
# Prime factors occurring exactly once among all sampled terms

The product of primes having exponent one in a number T is
at least radical(T)²/T. Combined with the common-endpoint estimate
this controls all the sampled terms simultaneously.
-/

namespace A211384Wide
open A211384ABC OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Finset Filter
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 1900000

variable {A W : ℕ} {S : Finset ℕ}

theorem simple_log {T : ℕ} (ht : 0<T) :
    2*L (radical T) ≤ L T + L (mass T 1 1) := by
  have h₀ := mass_estimate (A:=T) (B:=1) (X:=1) (Y:=1) ht (by decide) (by simp) 1
  have h₁ : radical 1=1 := by simp [radical]
  have h₂ : L 1=0 := by simp [L]
  simp only [Nat.cast_one,gain,mul_one,h₁,h₂,sub_zero,one_mul] at h₀
  linarith only [h₀]

theorem joint_mass {η : ℝ} (hη : 0<η) (hη' : η<1/2)
    (ht : (heightThreshold η:ℝ) ≤ L A-L W)
    (h : ∀ x∈S, 0<x ∧ x<A ∧ A≤x+W) :
    (#S:ℝ)*((1-2*η)*L A-2*L (radical A)-(#S+1)*L W) ≤
      L (mass (∏ x∈S,x) 1 1) := by
  have h₀ : 0<∏ x∈S,x := prod_pos fun x hx => (h x hx).1
  have h₁ : (∏ x∈S,x)≤ A^#S := by
    rw [←prod_const]
    exact prod_le_prod fun x hx => (h x hx).2.1.le
  have h₂ := lmono h₀ h₁
  rw [lpow] at h₂
  linarith only [simple_log h₀,joint_rad hη hη' ht h,h₂]

theorem interval_mass {η : ℝ} (hη : 0<η) (hη' : η<1/2)
    {M : ℕ} (ht : (heightThreshold η:ℝ) ≤ L (a M)-L W)
    (h : ∀ i∈S, 0< i ∧ i<M ∧ a M≤a i+W) :
    (#S:ℝ)*((1-2*η)*L (a M)-2*L (radical (a M))-(#S+1)*L W) ≤
      L (mass (∏ i∈S,a i) 1 1) := by
  have h₀ (x : ℕ) (hx : x∈S.image a) : 0<x ∧ x<a M ∧ a M≤x+W := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨h₁,h₂,h₃⟩ := h i hi
    exact ⟨pos i h₁,increasing h₂,h₃⟩
  have hinj := increasing.injective.injOn (s:=(S:Set ℕ))
  have h₁ := joint_mass hη hη' ht h₀
  rwa [card_image_of_injOn hinj,prod_image hinj] at h₁

#print axioms interval_mass
end A211384Wide
