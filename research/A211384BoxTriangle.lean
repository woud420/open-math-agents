import A211384TypeI
import A211384BoxTypeII

/-!
# Two triangle sums for the long bilinear term

Put the smaller index d in the inner block. The triangle with δ=0
includes the diagonal m=d, and the one with δ=1 omits it.
-/

noncomputable section
namespace A211384Vaughan
open Finset ArithmeticFunction A211384Box

def S (K N j : ℕ) := (Ioc 0 N).filter fun d => d/K = j

def J (b c : ℝ) (p δ d : ℕ) :=
  Ico (max (d+δ) (lower b p d)) (lower c p d)

def F (b c : ℝ) (h : ℤ) (p K δ : ℕ) (g : ℕ → ℝ) (d m : ℕ) : ℂ :=
  if K^2 < d ∧ m ∈ J b c p δ d then (g d:ℂ)*E (h*phase p (d*m)) else 0

def X (b c : ℝ) (h : ℤ) (p K δ : ℕ) (g : ℕ → ℝ) (j m : ℕ) : ℂ :=
  ∑ d ∈ S K ⌊c*p⌋₊ j, F b c h p K δ g d m

def triangle (b c : ℝ) (h : ℤ) (p K δ : ℕ) (f g : ℕ → ℝ) :=
  (∑ j ∈ range (⌊c*p⌋₊+1), ∑ m ∈ Ioc 0 ⌊c*p⌋₊, (f m:ℂ)*X b c h p K δ g j m) / (p:ℂ)

theorem mem_J {b c : ℝ} {p δ d m : ℕ} (hd : 0 < d) :
    m ∈ J b c p δ d ↔ d+δ ≤ m ∧ d*m ∈ band b c p := by
  rw [J,mem_Ico,max_le_iff,lower,lower, Nat.succ_le_iff, Nat.lt_succ_iff,
    Nat.div_lt_iff_lt_mul hd, Nat.le_div_iff_mul_le hd, mul_comm m d, band_mem]
  tauto

theorem J_mem {b c : ℝ} {p δ d m : ℕ} (hd : 0 < d) (hm : m ∈ J b c p δ d) :
    m ∈ Ioc 0 ⌊c*p⌋₊ := by
  obtain ⟨h₁,h₂⟩ := (mem_J hd).mp hm
  exact mem_Ioc.mpr ⟨by omega,(Nat.le_mul_of_pos_left m hd).trans (band_mem.mp h₂).2⟩

theorem X_zero (b c : ℝ) (h : ℤ) (p K δ : ℕ) (g : ℕ → ℝ) (j m : ℕ)
    (hz : ⌊c*p⌋₊ / m / K < j ∨ ⌊c*p⌋₊ / (K^2+1) < m) :
    X b c h p K δ g j m = 0 := by
  apply sum_eq_zero
  intro d hd
  obtain ⟨hd,hj⟩ := mem_filter.mp hd
  have hd' := (mem_Ioc.mp hd).1
  unfold F
  apply ite_eq_right
  rintro ⟨hk,hm⟩
  obtain ⟨h₁,h₂⟩ := (mem_J hd').mp hm
  have hdm := (band_mem.mp h₂).2
  rcases hz with hz|hz
  · have hle := (Nat.le_div_iff_mul_le (show 0 < m by omega)).mpr hdm
    have : d/K ≤ ⌊c*p⌋₊/m/K := Nat.div_le_div_right hle
    omega
  · have hle : m*(K^2+1) ≤ ⌊c*p⌋₊ :=
      (Nat.mul_le_mul_left m hk).trans (by rwa [mul_comm])
    exact hz.not_ge ((Nat.le_div_iff_mul_le (by positivity)).mpr hle)
