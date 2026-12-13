import Mathlib.Tactic

/-!
# A rationality test from a cubic and a quadratic approximation

For a root α of Dα³=M, the norm of y−Cα−Bα² multiplied by D²
is an integer. The approximations force its absolute value below one.
A linear resolvent then gives a small numerator and denominator.
-/

namespace A211384Bridge.Diagonal
set_option maxHeartbeats 2200000

private theorem identity {r s M D B C y U : ℤ} (hu : U=C*s*r+B*s^2) :
    r^6*(D^2*y^3-3*D*M*B*C*y-D*M*C^3-M^2*B^3)=
      (y*r^2-U)*(D^2*(y^2*r^4+y*r^2*U+U^2)-3*D*M*B*C*r^4)+
      (D*s^3-M*r^3)*(D*C^3*r^3+3*D*B*C*U*r+B^3*(D*s^3+M*r^3)) := by
  rw [hu];ring

theorem cubic {r s M D B C y N : ℤ} (hn : 100≤N) (hr : N^500≤r)
    (hs : 0<s) (hs' : s≤N*r) (hm : 0<M) (hm' : M≤N)
    (hd : 0<D) (hd' : D≤N) (hb : 0<B) (hb' : B≤N) (hc : 0<C) (hc' : C≤N)
    (h₁ : |D*s^3-M*r^3|≤N*r^2) (h₂ : |y*r^2-C*s*r-B*s^2|≤N*r) :
    ∃ a b : ℤ, 0<a ∧ 0<b ∧ a≤N^10 ∧ b≤N^10 ∧ D*a^3=M*b^3 := by
  have hN : 0<N := by omega
  have hR : N<r := by
    have : N^2≤r := (pow_le_pow_right₀ (by omega) (by decide : 2≤500)).trans hr
    nlinarith
  have hr₀ : 0<r := by omega
  let U := C*s*r+B*s^2
  have hu : 0<U := by unfold U;positivity
  have hu' : U≤2*N^3*r^2 := calc
    _ ≤ N*(N*r)*r+N*(N*r)^2 := by unfold U;gcongr
    _ = (N^2+N^3)*r^2 := by ring
    _ ≤ (N^3+N^3)*r^2 := by gcongr;omega
    _ = _ := by ring
  rw [sub_sub] at h₂
  change |y*r^2-U|≤N*r at h₂
  have hy : 0≤y := by
    by_contra! h
    have h₃ := mul_le_mul_of_nonneg_right (show y≤-1 by omega) (sq_nonneg r)
    linarith only [h₃,(abs_le.mp h₂).1,hu,mul_lt_mul_of_pos_right hR hr₀]
  have hy' : y≤3*N^3 := by
    apply le_of_mul_le_mul_right _ (show 0<r^2 by positivity)
    have h₃ : N*r≤N*r^2 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ (by omega) (by decide)) hN.le
    have h₄ : N*r^2≤N^3*r^2 := by gcongr;exact le_self_pow₀ (by omega) (by decide)
    linarith only [h₃,h₄,(abs_le.mp h₂).2,hu']
  have h₃ : |D^2*(y^2*r^4+y*r^2*U+U^2)-3*D*M*B*C*r^4|≤22*N^8*r^4 := by
    apply (abs_sub ..).trans
    rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    calc
      _ ≤ N^2*((3*N^3)^2*r^4+3*N^3*r^2*(2*N^3*r^2)+(2*N^3*r^2)^2)+3*N*N*N*N*r^4 := by
        gcongr
      _ = (19*N^8+3*N^4)*r^4 := by ring
      _ ≤ (19*N^8+3*N^8)*r^4 := by gcongr;omega
      _ = _ := by ring
  have h₄ : |D*C^3*r^3+3*D*B*C*U*r+B^3*(D*s^3+M*r^3)|≤9*N^7*r^3 := by
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ N*N^3*r^3+3*N*N*N*(2*N^3*r^2)*r+N^3*(N*(N*r)^3+N*r^3) := by gcongr
      _ = (2*N^4+6*N^6+N^7)*r^3 := by ring
      _ ≤ (2*N^7+6*N^7+N^7)*r^3 := by gcongr <;> omega
      _ = _ := by ring
  have h₅ : |r^6*(D^2*y^3-3*D*M*B*C*y-D*M*C^3-M^2*B^3)|<r^6 := by
    rw [identity (U:=U) rfl]
    apply lt_of_le_of_lt (abs_add_le ..)
    rw [abs_mul,abs_mul (D*s^3-M*r^3)]
    calc
      _ ≤ N*r*(22*N^8*r^4)+N*r^2*(9*N^7*r^3) := by gcongr
      _ = (22*N^9+9*N^8)*r^5 := by ring
      _ ≤ (22*N^9+9*N^9)*r^5 := by gcongr;omega
      _ = 31*N^9*r^5 := by ring
      _ < N^2*N^9*r^5 := by gcongr;nlinarith
      _ = N^11*r^5 := by ring
      _ ≤ r*r^5 := mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ (by omega) (by decide : 11≤500)).trans hr) (by positivity)
      _ = _ := by ring
  rw [abs_mul,abs_of_pos (by positivity : 0<r^6)] at h₅
  have h₆ := lt_of_mul_lt_mul_left (h₅.trans_eq (mul_one _).symm) (by positivity : 0≤r^6)
  have h₇ : D^2*y^3-3*D*M*B*C*y-D*M*C^3-M^2*B^3=0 := by
    rw [abs_lt] at h₆
    omega
  have h₈ : 4*N^5≤N^10 := calc
    _ ≤ N*N^5 := by gcongr;omega
    _ = N^6 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by omega) (by decide)
  refine ⟨D*C*y+B^2*M,D*(B*y+C^2),by positivity,by positivity,?_,?_,?_⟩
  · apply le_trans _ h₈
    calc
      _ ≤ N*N*(3*N^3)+N^2*N := by gcongr
      _ = 3*N^5+N^3 := by ring
      _ ≤ 3*N^5+N^5 := by gcongr;omega
      _ = _ := by ring
  · apply le_trans _ h₈
    calc
      _ ≤ N*(N*(3*N^3)+N^2) := by gcongr
      _ = 3*N^5+N^3 := by ring
      _ ≤ 3*N^5+N^5 := by gcongr;omega
      _ = _ := by ring
  linear_combination D*(D*C^3-M*B^3)*h₇

end A211384Bridge.Diagonal

#print axioms A211384Bridge.Diagonal.cubic
