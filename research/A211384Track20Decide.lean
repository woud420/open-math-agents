import A211384Track20Reverse

/-!
# Descent to every intermediate composite multiple from a single earlier term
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

/-- For every factorization, the unit step at sp is equivalent to an
equality entirely on the upper interval, under a bound on the earlier modulus. -/
theorem aligned_iff (h : Aligned n p q l V) (hl : r*s=l+1) (hr : 2≤r) (hs : 2≤ s)
    (hh : mult r (s*p)*M (s*p)≤a (s*p-1)) :
    Bad (s*p) ↔ a (n-1)+1=a (n-r)+mult r (s*p) := by
  have hp := h.limits.1
  have ht := Nat.le_mul_of_pos_left p (by omega : 0<s)
  have hy := Nat.mul_lt_mul_of_pos_left (by omega : 1<p) (show 0<s by omega)
  rw [mul_one] at hy
  have h₀ : r*(s*p)=n := by rw [←mul_assoc,hl,←h.first]
  have h₁ : (l+1)*(p-1)≤r*(s*p-1) := by
    rw [←hl,mul_assoc]
    exact Nat.mul_le_mul_left _ (by rw [Nat.mul_sub,mul_one];omega)
  have h₂ : r≤l+1 := Nat.le_of_dvd (by omega : 0<l+1) ⟨s,hl.symm⟩
  have h₃ := h.reverse_row h₂ h₁ (by omega : s*p-1≤ s*p) h₀.le
  have h₄ : a n<a (n-r)+a (s*p-1) := by
    have h₅ := increasing.monotone h₁
    rw [Nat.mul_sub r,mul_one,h₀] at h₅
    have h₆ := increasing.monotone (show p-1≤ s*p-1 by omega)
    have := h.unit_width
    omega
  have h₅ : a n=mult r (s*p)*a (s*p) := by rw [←mult_eq,h₀]
  have h₆ : a (n-r)=mult r (s*p-1)*a (s*p-1) := by
    rw [←mult_eq,Nat.mul_sub,mul_one,h₀]
  have h₇ : mult r (s*p)≤a (p-1) := by
    have h₈ := increasing.monotone (show p≤ s*p by omega)
    have h₉ := Nat.mul_le_mul_left (mult r (s*p)) h₈
    rw [←h₅,h.top,mul_comm (a p)] at h₉
    exact (Nat.le_of_mul_le_mul_right h₉ (pos p h.left.pos)).trans h.unit_width.2.le
  have h₈ := increasing.monotone (show p-1≤ s*p-1 by omega)
  have hp' : ¬(s*p).Prime := Nat.not_prime_of_dvd_of_ne (dvd_mul_right s p) (by omega) hy.ne
  have hw : a (r*(s*p))≤a (r*(s*p-1))+a (s*p-1) := by
    rw [Nat.mul_sub,mul_one,h₀];exact h₄.le
  rw [←h.bad.2.2.2.2]
  constructor
  · intro hu
    have ht' := ((final_iff (by omega) hp' hr (h₇.trans h₈) hw).mp hu).1
    rw [ht'] at h₆
    rw [h₅,hu.2.2.2.2,mul_add,mul_one,h₆]
  intro he
  have h₉ := increasing (by omega : s*p-1<s*p)
  have h₁₀ := (Nat.mul_le_mul_left (mult r (s*p)) (greedy (s*p) (by omega))).trans hh
  rw [Nat.mul_sub,←h₅] at h₁₀
  have h₁₁ : mult r (s*p)=mult r (s*p-1) := by
    by_contra! hz
    have h₁₁ := Nat.mul_le_mul_right (a (s*p-1)) (lt_of_le_of_ne h₃ hz)
    rw [Nat.succ_mul,←h₆] at h₁₁
    have := mult_lower (show 0<s*p by omega) r
    omega
  have h₁₂ : mult r (s*p)≠0 := by
    have := mult_lower (show 0<s*p by omega) r
    omega
  have h₁₃ : a (s*p)=a (s*p-1)+1 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h₁₂)
    rw [←h₅,mul_add,mul_one,h₁₁,←h₆,←h₁₁,he]
  exact ⟨by omega,hp',by omega,by omega,h₁₃⟩

end A211384Track20
#print axioms A211384Track20.aligned_iff
