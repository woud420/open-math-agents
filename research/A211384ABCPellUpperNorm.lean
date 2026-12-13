import Mathlib.Tactic

/-!
# A norm estimate for a cubic and a quadratic

A simultaneous approximate root forces a vanishing cubic norm.
-/

namespace A211384ABC.UpperSlope

set_option maxHeartbeats 2500000

def form (a b c M : ℤ) : ℤ := a^3+M*b^3+M^2*c^3-3*M*a*b*c

private theorem norm_identity {h x M a b c : ℤ} :
    h^6*form a b c M =
      (a*h^2+b*h*x+c*x^2)*
        ((a*h^2)^2+(b*h*x)^2+(c*x^2)^2-(a*h^2)*(b*h*x)-(a*h^2)*(c*x^2)-(b*h*x)*(c*x^2)) +
      (M*h^3-x^3)*(h^3*b^3+(M*h^3+x^3)*c^3-3*h^3*a*b*c) := by
  unfold form
  ring

theorem norm_limit {g N h x M a b c : ℤ}
    (hn : 100≤N) (hh : 0<h) (hx : 0≤x) (hx' : x≤N*h) (hg : 0<g)
    (ha : |a|≤N) (hb : |b|≤N) (hc : |c|≤N) (hm : 0≤M) (hm' : M≤N)
    (h₀ : g*|M*h^3-x^3|≤N*h^3) (h₁ : g*|a*h^2+b*h*x+c*x^2|≤N*h^2)
    (h₂ : form a b c M≠0) : g≤N^8 := by
  have hn₀ : 0<N := by omega
  let T := N^3*h^2
  have ht : 0<T := by unfold T;positivity
  have h₃ : |a*h^2|≤T := by
    rw [abs_mul,abs_pow,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_right (ha.trans (le_self_pow₀ (by omega) (by decide))) (sq_nonneg _)
  have h₄ : |b*h*x|≤T := by
    rw [abs_mul,abs_mul,abs_of_pos hh,abs_of_nonneg hx]
    calc
      _ ≤ N*h*(N*h) := by gcongr
      _ = N^2*h^2 := by ring
      _ ≤ _ := by unfold T;gcongr;omega
  have h₅ : |c*x^2|≤T := by
    rw [abs_mul,abs_pow,abs_of_nonneg hx]
    calc
      _ ≤ N*(N*h)^2 := by gcongr
      _ = _ := by unfold T;ring
  have h₆ : |(a*h^2)^2+(b*h*x)^2+(c*x^2)^2-(a*h^2)*(b*h*x)-
      (a*h^2)*(c*x^2)-(b*h*x)*(c*x^2)| ≤ 6*T^2 := by
    apply (abs_sub ..).trans
    refine le_trans (add_le_add_left (abs_sub _ _) _) ?_
    refine le_trans (add_le_add_left (add_le_add_left (abs_sub _ _) _) _) ?_
    rw [abs_of_nonneg (by positivity : 0≤(a*h^2)^2+(b*h*x)^2+(c*x^2)^2),←sq_abs (a*h^2),
      ←sq_abs (b*h*x),←sq_abs (c*x^2),abs_mul (a*h^2),abs_mul (a*h^2),abs_mul (b*h*x)]
    calc
      _ ≤ T^2+T^2+T^2+T*T+T*T+T*T := by gcongr
      _ = _ := by ring
  have h₇ : |h^3*b^3+(M*h^3+x^3)*c^3-3*h^3*a*b*c| ≤ 6*N^6*h^3 := by
    apply (abs_sub ..).trans
    refine le_trans (add_le_add_left (abs_add_le _ _) _) ?_
    simp only [abs_mul,abs_pow,abs_of_pos hh,abs_of_nonneg (by positivity : 0≤M*h^3+x^3),
      abs_of_pos (by decide : 0<(3:ℤ))]
    calc
      _ ≤ h^3*N^3+(N*h^3+(N*h)^3)*N^3+3*h^3*N*N*N := by gcongr
      _ = (4*N^3+N^4+N^6)*h^3 := by ring
      _ ≤ (4*N^6+N^6+N^6)*h^3 := by gcongr <;> omega
      _ = _ := by ring
  have h₈ := abs_pos.mpr h₂
  apply le_of_mul_le_mul_right _ (show 0<h^6 by positivity)
  calc
    g*h^6 ≤ g*|h^6*form a b c M| := by
      rw [abs_mul,abs_pow,abs_of_pos hh]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) h₈) hg.le
    _ ≤ N*h^2*(6*T^2)+N*h^3*(6*N^6*h^3) := by
      rw [norm_identity]
      apply (mul_le_mul_of_nonneg_left (abs_add_le ..) hg.le).trans
      rw [mul_add,abs_mul,abs_mul,←mul_assoc,←mul_assoc g |M*h^3-x^3|]
      exact add_le_add (mul_le_mul h₁ h₆ (by positivity) (by positivity))
        (mul_le_mul h₀ h₇ (by positivity) (by positivity))
    _ = 12*N^7*h^6 := by unfold T;ring
    _ ≤ _ := by rw [pow_succ' N 7];gcongr;omega

end A211384ABC.UpperSlope

#print axioms A211384ABC.UpperSlope.norm_limit
