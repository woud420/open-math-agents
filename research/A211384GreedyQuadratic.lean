import A211384GreedyTest

/-!
# The symmetric equation for a difference of two between doubling quotients
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


def conic (P x y : ℤ) : Prop := x^2+y^2-P*x*y-3*(x+y)+2=0

def orbit (P s : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => s
  | k+2 => P*orbit P s (k+1)+3-orbit P s k

theorem conic_descent (P x y : ℤ) (hx : 0≤x) (hxy : x<y) (h : conic P x y) :
    ∃ s n, (s=1 ∨ s=2) ∧ orbit P s n=x ∧ orbit P s (n+1)=y := by
  unfold conic at h
  by_cases hz : x=0
  · subst x
    exact ⟨y,0,by have : (y-1)*(y-2)=0 := by linarith
                  rcases mul_eq_zero.mp this with h|h <;> omega,rfl,rfl⟩
  let r := P*x+3-y
  have h₀ : y*r=(x-1)*(x-2) := by unfold r;linear_combination -h
  have hr : 0≤r := by
    by_contra! hn
    have h₁ := mul_neg_of_pos_of_neg (by omega : 0<y) hn
    rcases eq_or_lt_of_le (by omega : 1≤x) with h₁'|h₁'
    · rw [←h₁'] at h₀
      nlinarith
    nlinarith [mul_nonneg (by omega : 0≤x-1) (by omega : 0≤x-2)]
  have hrx : r<x := by
    by_contra! hn
    nlinarith [show 1≤x by omega,mul_le_mul_of_nonneg_left hn (by omega : 0≤y),
      mul_lt_mul_of_pos_right hxy (by omega : 0<x)]
  have h' : conic P r x := by
    unfold conic r
    linear_combination h
  obtain ⟨s,n,hs,h₁,h₂⟩ := conic_descent P r x hr hrx h'
  exact ⟨s,n+1,hs,h₂,by rw [orbit,h₁,h₂];unfold r;ring⟩
termination_by x.toNat
decreasing_by omega

theorem scaled_equation {X K E : ℕ} (hx : X+K=K*E+1) (hx₀ : 0<X)
    (hd : (K+2)*E∣X^2-1) :
    ∃ P : ℤ, (K+2:ℤ)^2+4*(E:ℤ)^2-P*((K:ℤ)+2)*E-6*((K:ℤ)+2)-12*E+8=0 := by
  obtain ⟨w,hw⟩ := hd
  have h₀ : (X:ℤ)^2-1=(K+2:ℤ)*E*w := by
    have : 1≤X^2 := Nat.one_le_pow _ _ hx₀
    exact_mod_cast hw
  have h₁ : (X:ℤ)+K=K*E+1 := by exact_mod_cast hx
  refine ⟨(w:ℤ)-(K-2:ℤ)*(E-2)-2,?_⟩
  linear_combination h₀-((X:ℤ)+K*E-K+1)*h₁

#print axioms conic_descent
#print axioms scaled_equation
end A211384Greedy
