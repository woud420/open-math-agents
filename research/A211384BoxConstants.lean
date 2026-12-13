import A211384BoxStrict
import A211384BoxUniformHit

/-!
# Uniform dependence on the frequency and the band

The reciprocal-sum constant is a polynomial of degree four. When the
band grows by x and the frequency by at most x⁴, both constants in the
bilinear estimates grow by at most a fixed multiple of x⁹.
-/

noncomputable section
namespace A211384Vaughan
open Finset Filter Topology ArithmeticFunction A211384Box
open scoped ArithmeticFunction.zeta
set_option maxHeartbeats 1800000

theorem recip_le {D B x : ℝ} (hd : 0 ≤ D) (hx : 1 ≤ x) (hle : D ≤ B*x^2) :
    reciprocalConstant D ≤ reciprocalConstant B*x^8 := by
  have hx' : 0 < x := by linarith
  have hb : 0 ≤ B := nonneg_of_mul_nonneg_left (hd.trans hle) (by positivity)
  have hp (n : ℕ) (hn : n ≤ 8) : x^n ≤ x^8 := pow_le_pow_right₀ hx hn
  have h₁ := hp 2 (by decide)
  have h₂ := hp 4 (by decide)
  have h₃ := hp 6 (by decide)
  calc
    _ ≤ reciprocalConstant (B*x^2) := by
      unfold reciprocalConstant
      gcongr
    _ = (5*B)*x^2+B^2*x^4+(2*Real.pi+1)*B^3*x^6+2*B^4*x^8 := by
      unfold reciprocalConstant
      ring
    _ ≤ (5*B)*x^8+B^2*x^8+(2*Real.pi+1)*B^3*x^8+2*B^4*x^8 := by gcongr
    _ = _ := by unfold reciprocalConstant; ring

def envelope (b c A : ℝ) := 2*b^2+(c+(c+1))/b+A/b^2

theorem control_D {b c A x : ℝ} {h : ℤ} (hb : 0 < b) (hc : b < c)
    (hx : 1 ≤ x) (hf : |(h:ℝ)| ≤ A*x^4) :
    typeID (b*x) (c*x) h ≤ envelope b c A*x^2 ∧
    typeIID (b*x) (c*x) (max (c*x) 1) h ≤ envelope b c A*x^2 := by
  have hc' := hb.trans hc
  have hx' : 0 < x := by linarith
  have h₁ : max (c*x) 1 ≤ (c+1)*x := by
    rw [add_mul,one_mul]
    exact max_le (le_add_of_nonneg_right hx'.le) (le_add_of_nonneg_left (by positivity) |>.trans' hx)
  have h₂ : (c*x + max (c*x) 1)/(b*x) ≤ (c+(c+1))/b*x^2 := by
    calc
      _ ≤ (c*x+(c+1)*x)/(b*x) := by gcongr
      _ = (c+(c+1))/b := by field_simp
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx)
  have h₃ : |(h:ℝ)|/(b*x)^2 ≤ A/b^2*x^2 := by
    calc
      _ ≤ A*x^4/(b*x)^2 := by gcongr
      _ = _ := by field_simp
  have h₄ : (c*x+1)/(b*x) ≤ (c*x + max (c*x) 1)/(b*x) := by
    gcongr
    exact le_max_right _ _
  unfold typeID typeIID envelope
  constructor <;> linarith only [h₂,h₃,h₄,sq_nonneg (b*x)]

def envelopeC (b c A : ℝ) := reciprocalConstant (envelope b c A)*b

theorem control_C {b c A x : ℝ} {h : ℤ} (hb : 0 < b) (hc : b < c)
    (hx : 1 ≤ x) (hf : |(h:ℝ)| ≤ A*x^4) :
    typeIConstant (b*x) (c*x) h ≤ envelopeC b c A*x^9 ∧
    typeIIConstant (b*x) (c*x) (max (c*x) 1) h ≤ envelopeC b c A*x^9 := by
  have hx' : 0 < x := by linarith
  have hb' := mul_pos hb hx'
  have hc' := mul_lt_mul_of_pos_right hc hx'
  obtain ⟨h₁,h₂⟩ := control_D hb hc hx hf
  have h₃ := recip_le (typeID_bounds hb' hc' h).1.le hx h₁
  have h₄ := recip_le (typeIID_bounds hb' hc' (le_max_right (c*x) 1) h).1.le hx h₂
  unfold typeIConstant typeIIConstant envelopeC
  rw [show reciprocalConstant (envelope b c A)*b*x^9 =
    reciprocalConstant (envelope b c A)*x^8*(b*x) by ring]
  exact ⟨mul_le_mul_of_nonneg_right h₃ hb'.le,mul_le_mul_of_nonneg_right h₄ hb'.le⟩

end A211384Vaughan
