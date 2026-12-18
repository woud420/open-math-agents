import A211384Aligned21Binary

/-!
# A genuine smaller counterexample at any composite quotient of the upper cofactor
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

theorem final_cost_descent (h : Aligned n p q l V)
    (hr : 2≤r) (hs : 2≤ s) (hl : r*s=l+1)
    (hc : mult r (s*p)*M (s*p)≤a (s*p-1))
    (hw : a (n-1)+1<a (n-r)+2*mult r (s*p)) :
    Bad (s*p) ∧ Earlier n := by
  have hp := h.limits.1
  have ht := Nat.le_mul_of_pos_left p (by omega : 0<s)
  have hx := Nat.mul_lt_mul_of_pos_right (by omega : 1<r) (show 0<s*p by omega)
  rw [one_mul,←mul_assoc,hl,←h.first] at hx
  have hy := Nat.mul_lt_mul_of_pos_left (by omega : 1<p) (show 0<s by omega)
  rw [mul_one] at hy
  have h₀ : r*(s*p)=n := by rw [←mul_assoc,hl,←h.first]
  have h₁ : (l+1)*(p-1)≤r*(s*p-1) := by
    rw [←hl,mul_assoc]
    exact Nat.mul_le_mul_left _ (by rw [Nat.mul_sub,mul_one];omega)
  have h₂ : r≤l+1 := Nat.le_of_dvd (by omega : 0<l+1) ⟨s,hl.symm⟩
  have h₃ := h.reverse_cost h₂ h₁ (by omega : s*p-1<s*p) h₀.le
  dsimp only at h₃
  have h₄ := Nat.mul_le_mul_left (mult r (s*p)) (greedy (s*p) (by omega))
  have h₅ := h₄.trans hc
  have h₆ := increasing (Nat.mul_lt_mul_of_pos_left (by omega : s*p-1<s*p) (by omega : 0<r))
  have h₇ := h₃.2.2.2.2.mpr (by
    obtain ⟨ha,hb,_,hd,_⟩ := h₃
    omega)
  have h₈ : r*(s*p-1)=n-r := by rw [Nat.mul_sub,mul_one,h₀]
  have h₁₁ := h.bad.2.2.2.2
  have h₁₂ : a n=mult r (s*p)*a (s*p) := by rw [←mult_eq,h₀]
  have h₁₃ : a (n-r)=mult r (s*p)*a (s*p-1) := by rw [h₇,←mult_eq,h₈]
  have h₁₄ := increasing (show s*p-1<s*p by omega)
  have hb : Bad (s*p) := by
    refine ⟨by omega,Nat.not_prime_of_dvd_of_ne (dvd_mul_right s p) (by omega) hy.ne,
      by omega,by omega,?_⟩
    by_contra! hh
    have := Nat.mul_le_mul_left (mult r (s*p)) (by omega : a (s*p-1)+2≤a (s*p))
    rw [mul_add,mul_two] at this
    omega
  exact ⟨hb,s*p,hx,hb⟩

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.final_cost_descent
