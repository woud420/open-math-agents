import A211384Track20Barrier

/-!
# Recovering the exact earlier increment from the top row
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19
variable {l s V : ℕ}

theorem recover (h : Aligned n p q l V) (hl : r*s=l+1)
    (hs : 2≤ s) (he : mult s (p-1)=mult s p) :
    let D := a (s*p)-a (s*p-1)
    let F := mult r (s*(p-1))
    a (n-1)+1 = a (n-r)+F*D ∧ F*mult s (p-1)=V+1 ∧
    (Bad (s*p) ↔ a (n-1)+1<a (n-r)+2*F) := by
  intro D F
  have hp := h.limits.1
  have ht := Nat.le_mul_of_pos_left p (by omega : 0<s)
  have hy := Nat.mul_lt_mul_of_pos_left (by omega : 1<p) (show 0<s by omega)
  rw [mul_one] at hy
  have h₀ : r*(s*p)=n := by rw [←mul_assoc,hl,←h.first]
  have h₁ : (l+1)*(p-1)≤r*(s*p-1) := by
    rw [←hl,mul_assoc]
    exact Nat.mul_le_mul_left _ (by rw [Nat.mul_sub,mul_one];omega)
  have h₂ : r≤l+1 := Nat.le_of_dvd (by omega : 0<l+1) ⟨s,hl.symm⟩
  have h₃ := h.reverse_factor hl
  have h₄ := h₃.1.eq_or_lt.resolve_right (fun hh => (h₃.2.2.mp hh).ne he)
  have h₅ := h.reverse_row h₂ h₁ (by omega : s*p-1≤ s*p) h₀.le
  have h₆ := h.reverse_row h₂ (by rw [←mul_assoc,hl] : (l+1)*(p-1)≤r*(s*(p-1)))
    (by rw [Nat.mul_sub,mul_one];omega : s*(p-1)≤ s*p-1)
    ((Nat.mul_le_mul_left r (Nat.sub_le (s*p) 1)).trans h₀.le)
  have h₇ : mult r (s*p-1)=F := by unfold F;omega
  have h₈ : r*(s*p-1)=n-r := by rw [Nat.mul_sub,mul_one,h₀]
  have h₉ : a n=F*a (s*p) := by unfold F;rw [←h₄,←mult_eq,h₀]
  have h₁₀ : a (n-r)=F*a (s*p-1) := by rw [←h₇,←mult_eq,h₈]
  have h₁₁ := increasing (show s*p-1<s*p by omega)
  have h₁₂ : a (n-1)+1 = a (n-r)+F*D := by
    unfold D
    rw [←h.bad.2.2.2.2,h₉,h₁₀,←mul_add,Nat.add_sub_of_le h₁₁.le]
  have h₁₃ : F*mult s (p-1)=V+1 := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ (show 0<p-1 by omega))
    unfold F
    rw [mul_assoc,←mult_eq,←mult_eq,←mul_assoc,hl,mult_eq,h.quotients.2.2.1]
  have hf := Nat.pos_of_mul_pos_right (by omega : 0<F*mult s (p-1))
  refine ⟨h₁₂,h₁₃,?_,?_⟩
  · intro hu
    have h₁₄ : D=1 := by unfold D;rw [hu.2.2.2.2];omega
    rw [h₁₄,mul_one] at h₁₂
    omega
  intro hw
  have hd : D<2 := Nat.lt_of_mul_lt_mul_left (a:=F) (by omega)
  exact ⟨by omega,Nat.not_prime_of_dvd_of_ne (dvd_mul_right s p) (by omega) hy.ne,
    by omega,by omega,by unfold D at hd;omega⟩

end A211384Track20
#print axioms A211384Track20.recover
