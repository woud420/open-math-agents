import A211384CompositeQuadratic

/-!
# Nonzero residual in the quadratic approximation

Modulo 13 the leading coefficient in the residual has no root.
In the range m ≥ 10^31 n a simple estimate makes the leading
term strictly dominate. The residual is also O(m n³).
-/

namespace A211384Composite.Pell
set_option maxHeartbeats 2500000
variable {c m n t : ℤ}

def P (c n : ℤ) := n^2+64512000*c^2*n-22658678784000*c^4
def Q (c n : ℤ) := n^2-386340864*c^2*n+653864730624000*c^4

private theorem P_nonzero (hc : 1≤c) (hc' : c≤3) (n : ℤ) :
    P c n ≠ 0 := by
  have hall : ∀ x y : ZMod 13, x≠0 →
      y^2+64512000*x^2*y-22658678784000*x^4 ≠ 0 := by decide +kernel
  have h₁ : (c : ZMod 13) ≠ 0 := by
    interval_cases c <;> decide +kernel
  intro h
  unfold P at h
  have hh := congrArg (fun z : ℤ => (z : ZMod 13)) h
  push_cast at hh
  exact hall _ _ h₁ hh

private theorem P_lower (hc : 1≤c) (hc' : c≤3) (hn : 1≤n) :
    n^2 ≤ 10^16 * |P c n| := by
  by_cases h : n ≤ 10^8
  · have h₁ : 0 < |P c n| := abs_pos.mpr (P_nonzero hc hc' n)
    have h₂ := mul_le_mul h h (by omega) (by norm_num : (0:ℤ)≤10^8)
    nlinarith only [h₂,h₁]
  have h₁ : c^4 ≤ 81 := by
    calc
      c^4 ≤ 3^4 := by gcongr
      _ = 81 := by decide
  have h₂ := mul_le_mul (le_of_not_ge h) (le_of_not_ge h) (by norm_num : (0:ℤ)≤10^8) (by omega)
  have h₃ : 0≤64512000*c^2*n := by positivity
  have h₄ := le_abs_self (P c n)
  unfold P at *
  nlinarith only [h₁,h₂,h₃,h₄]

private theorem upper (hc : 1≤c) (hc' : c≤3) (hn : 1≤n) :
    |P c n| ≤ 10^16*n^2 ∧ |Q c n| ≤ 10^17*n^2 := by
  have h₁ : c^4 ≤ 81 := by
    calc
      c^4 ≤ 3^4 := by gcongr
      _ = 81 := by decide
  have h₂ : c^2*n≤9*n := by
    apply mul_le_mul_of_nonneg_right _ (by omega)
    exact pow_le_pow_left₀ (by omega) hc' 2
  have h₃ : 0≤c^2*n := by positivity
  have h₄ := sq_nonneg (c^2)
  unfold P Q
  constructor <;> apply abs_le.mpr <;> constructor <;>
    nlinarith only [h₁,h₂,h₃,h₄,hn]

theorem remainder_bounds (hc : 1≤c) (hc' : c≤3) (hn : 1≤n)
    (hm : 10^31*n ≤ m) :
    0 < |residue c m n| ∧ |residue c m n| ≤ 10^21*m*n^3 := by
  have hn₀ : 0<n := by omega
  have hm₀ : 0 < m := by omega
  have h₀ : n ≤ m := by omega
  obtain ⟨h₁,h₂⟩ := upper hc hc' hn
  have h₃ := P_lower hc hc' hn
  have he : residue c m n=n*(8064*c*m*P c n-n*Q c n) := by rfl
  rw [he,abs_mul,abs_of_pos hn₀]
  have h₄ : |8064*c*m*P c n|=8064*c*m*|P c n| := by
    rw [abs_mul,abs_of_pos (by positivity : 0<8064*c*m)]
  have h₅ : |n*Q c n|=n*|Q c n| := by rw [abs_mul,abs_of_pos hn₀]
  have h₆ : 8064*c*m*|P c n| ≤ 25000*10^16*m*n^2 := by
    have h := mul_le_mul_of_nonneg_right hc' hm₀.le
    have h' := mul_le_mul (show 8064*c*m≤25000*m by nlinarith only [h,hm₀])
      h₁ (abs_nonneg _) (by positivity)
    nlinarith only [h']
  have h₇ : n*|Q c n| ≤ 10^17*m*n^2 := by
    nlinarith only [mul_le_mul h₀ h₂ (abs_nonneg _) hm₀.le]
  constructor
  · apply mul_pos hn₀
    apply abs_pos.mpr
    intro hh
    have h₈ : 8064*c*m*|P c n|=n*|Q c n| := by
      rw [←h₄,←h₅,sub_eq_zero.mp hh]
    have h₉ : 8000*10^31*n≤8064*c*m := by
      have h := mul_le_mul_of_nonneg_right hc hm₀.le
      nlinarith only [h,hm,hn₀]
    have h₁₀ := mul_le_mul h₉ h₃ (sq_nonneg _) (by positivity)
    nlinarith only [h₁₀,h₈,mul_le_mul_of_nonneg_left h₂ hn₀.le,pow_pos hn₀ 3]
  have h₈ := abs_sub (8064*c*m*P c n) (n*Q c n)
  rw [h₄,h₅] at h₈
  nlinarith only [mul_le_mul_of_nonneg_left
    (h₈.trans (add_le_add h₆ h₇)) hn₀.le,
    mul_pos hm₀ (pow_pos hn₀ 3)]

end A211384Composite.Pell

#print axioms A211384Composite.Pell.remainder_bounds
